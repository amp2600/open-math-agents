import OMAStatements.S_mo_347823
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MO347823

private def swapAxes {K : Type} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun x := ![a * x 1, b * x 0]
  invFun x := ![x 1 / b, x 0 / a]
  left_inv x := by
    funext i
    fin_cases i
    · change b * x 0 / b = x 0
      rw [mul_comm b, mul_div_cancel_right₀ _ hb]
    · change a * x 1 / a = x 1
      rw [mul_comm a, mul_div_cancel_right₀ _ ha]
  right_inv x := by
    funext i
    fin_cases i
    · change a * (x 0 / a) = x 0
      rw [mul_comm a, div_mul_cancel₀ _ ha]
    · change b * (x 1 / b) = x 1
      rw [mul_comm b, div_mul_cancel₀ _ hb]
  map_add' x y := by
    funext i
    fin_cases i
    · change a * (x 1 + y 1) = a * x 1 + a * y 1
      exact mul_add ..
    · change b * (x 0 + y 0) = b * x 0 + b * y 0
      exact mul_add ..
  map_smul' c x := by
    funext i
    fin_cases i
    · change a * (c * x 1) = c * (a * x 1)
      rw [mul_left_comm]
    · change b * (c * x 0) = c * (b * x 0)
      rw [mul_left_comm]

private theorem swapPairs :
    ∀ (K : Type) [Field K]
      (p : Fin 4 → Projectivization K (Fin 2 → K)),
      Function.Injective p →
      ∃ e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
        Projectivization.map e.toLinearMap e.injective (p 0) = p 1 ∧
        Projectivization.map e.toLinearMap e.injective (p 1) = p 0 ∧
        Projectivization.map e.toLinearMap e.injective (p 2) = p 3 ∧
        Projectivization.map e.toLinearMap e.injective (p 3) = p 2 := by
  intro K _ p hp
  let V := Fin 2 → K
  have h01 : p 0 ≠ p 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hp h)
  have hli := (Projectivization.linearIndependent_pair_iff_ne (K := K)).2 h01
  let b := basisOfLinearIndependentOfCardEqFinrank (V := V) hli
    (Module.finrank_fintype_fun_eq_card K).symm
  have hb₀ : b 0 = (p 0).rep := by simp [b]
  have hb₁ : b 1 = (p 1).rep := by simp [b]
  let B := b.equivFun
  have h₀₀ : B (p 0).rep 0 = 1 := by simp [B, ← hb₀, Module.Basis.equivFun_self]
  have h₀₁ : B (p 0).rep 1 = 0 := by simp [B, ← hb₀, Module.Basis.equivFun_self]
  have h₁₀ : B (p 1).rep 0 = 0 := by simp [B, ← hb₁, Module.Basis.equivFun_self]
  have h₁₁ : B (p 1).rep 1 = 1 := by simp [B, ← hb₁, Module.Basis.equivFun_self]
  have rep_of_smul (i j : Fin 4) {t : K} (h : t • (p j).rep = (p i).rep) : p i = p j := by
    calc
      p i = Projectivization.mk K (p i).rep (p i).rep_nonzero :=
        (Projectivization.mk_rep _).symm
      _ = Projectivization.mk K (p j).rep (p j).rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨t, h⟩
      _ = p j := Projectivization.mk_rep _
  have nonzero₀ (i : Fin 4) (hi : i ≠ 1) : B (p i).rep 0 ≠ 0 := by
    intro hz
    apply hi
    apply hp
    apply rep_of_smul i 1 (t := B (p i).rep 1)
    apply B.injective
    rw [map_smul]
    funext j
    fin_cases j
    · change B (p i).rep 1 * B (p 1).rep 0 = B (p i).rep 0
      simp [h₁₀, hz]
    · change B (p i).rep 1 * B (p 1).rep 1 = B (p i).rep 1
      simp [h₁₁]
  have nonzero₁ (i : Fin 4) (hi : i ≠ 0) : B (p i).rep 1 ≠ 0 := by
    intro hz
    apply hi
    apply hp
    apply rep_of_smul i 0 (t := B (p i).rep 0)
    apply B.injective
    rw [map_smul]
    funext j
    fin_cases j
    · change B (p i).rep 0 * B (p 0).rep 0 = B (p i).rep 0
      simp [h₀₀]
    · change B (p i).rep 0 * B (p 0).rep 1 = B (p i).rep 1
      simp [h₀₁, hz]
  let a := B (p 2).rep 0
  let b' := B (p 2).rep 1
  let c := B (p 3).rep 0
  let d := B (p 3).rep 1
  let S := swapAxes (a * c) (b' * d)
    (mul_ne_zero (nonzero₀ 2 (by decide)) (nonzero₀ 3 (by decide)))
    (mul_ne_zero (nonzero₁ 2 (by decide)) (nonzero₁ 3 (by decide)))
  let E := (B.trans S).trans B.symm
  have coords (i : Fin 4) : B (E (p i).rep) = S (B (p i).rep) := by simp [E]
  have sends (i j : Fin 4) (t : K)
      (h : t • B (p j).rep = S (B (p i).rep)) :
      Projectivization.map E.toLinearMap E.injective (p i) = p j := by
    conv_lhs => rw [← Projectivization.mk_rep (p i)]
    rw [Projectivization.map_mk]
    conv_rhs => rw [← Projectivization.mk_rep (p j)]
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨t, B.injective ?_⟩
    change B (t • (p j).rep) = B (E (p i).rep)
    rw [map_smul, coords]
    exact h
  refine ⟨E, sends 0 1 (b' * d) ?_, sends 1 0 (a * c) ?_,
    sends 2 3 (a * b') ?_, sends 3 2 (c * d) ?_⟩
  · funext j
    fin_cases j
    · change b' * d * B (p 1).rep 0 = a * c * B (p 0).rep 1
      simp [h₁₀, h₀₁]
    · change b' * d * B (p 1).rep 1 = b' * d * B (p 0).rep 0
      rw [h₁₁, h₀₀]
  · funext j
    fin_cases j
    · change a * c * B (p 0).rep 0 = a * c * B (p 1).rep 1
      rw [h₀₀, h₁₁]
    · change a * c * B (p 0).rep 1 = b' * d * B (p 1).rep 0
      simp [h₀₁, h₁₀]
  · funext j
    fin_cases j
    · change a * b' * c = a * c * b'
      ring
    · change a * b' * d = b' * d * a
      ring
  · funext j
    fin_cases j
    · change c * d * a = a * c * d
      ring
    · change c * d * b' = b' * d * c
      ring

private theorem affineVector_ne_zero {K : Type} [Field K] (t : K) :
    (![t, 1] : Fin 2 → K) ≠ 0 := fun h => by
  have he := congrFun h 1
  simp at he

private def affinePoint {K : Type} [Field K] (t : K) :
    Projectivization K (Fin 2 → K) :=
  Projectivization.mk K ![t, 1] (affineVector_ne_zero t)

private theorem affinePoint_injective {K : Type} [Field K] :
    Function.Injective (affinePoint (K := K)) := by
  intro s t h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have ha₁ := congrFun ha (1 : Fin 2)
  change a * 1 = 1 at ha₁
  have ha₀ := congrFun ha (0 : Fin 2)
  change a * t = s at ha₀
  simpa [show a = 1 by simpa using ha₁] using ha₀.symm

end MO347823

open MO347823 OMA.S_mo_347823 in
theorem OMA.solution : type_of% @OMA.S_mo_347823.main := by
  intro K _ _ F L _ hhom h_inf f hf hdeg hsep
  classical
  let T := f.roots.toFinset
  have hT : T.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let idx : T ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hT)
  let p (i : Fin 4) := affinePoint (idx.symm i : K)
  have hp : Function.Injective p := fun _ _ h =>
    idx.symm.injective (Subtype.ext (affinePoint_injective h))
  have f_ne : f ≠ 0 := by
    intro he
    simp [he] at hdeg
  have match_point (u : Fin 2 → K) (hu : u ≠ 0) :
      Projectivization.mk K u hu ∈ sectionPoints F L ↔ F (L u) = 0 := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K u hu
    change F (L (Projectivization.mk K u hu).rep) = 0 ↔ F (L u) = 0
    rw [← ha]
    change F (L ((a : K) • u)) = 0 ↔ F (L u) = 0
    rw [map_smul, hhom, mul_eq_zero, or_iff_right (pow_ne_zero _ a.ne_zero)]
  have exact_range (q : Projectivization K (Fin 2 → K)) :
      q ∈ sectionPoints F L ↔ q ∈ Set.range p := by
    constructor
    · intro hq
      let v := q.rep
      have hz : F (L v) = 0 := hq
      have hv₁ : v 1 ≠ 0 := by
        intro hv₁₀
        have hv₀ : v 0 ≠ 0 := by
          intro hv₀₀
          apply q.rep_nonzero
          funext i
          fin_cases i
          · exact hv₀₀
          · exact hv₁₀
        have hv : v = v 0 • (![1, 0] : Fin 2 → K) := by
          funext i
          fin_cases i
          · change v 0 = v 0 * 1
            rw [mul_one]
          · change v 1 = v 0 * 0
            simpa using hv₁₀
        rw [hv, map_smul, hhom] at hz
        exact (mul_ne_zero (pow_ne_zero _ hv₀) h_inf) hz
      let t := v 0 / v 1
      have hv : v = v 1 • (![t, 1] : Fin 2 → K) := by
        funext i
        fin_cases i
        · change v 0 = v 1 * (v 0 / v 1)
          rw [mul_comm, div_mul_cancel₀ _ hv₁]
        · change v 1 = v 1 * 1
          rw [mul_one]
      have hroot : t ∈ T := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots f_ne]
        change f.eval t = 0
        rw [hf]
        rw [hv, map_smul, hhom] at hz
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hv₁)
      refine ⟨idx ⟨t, hroot⟩, ?_⟩
      have hs : affinePoint t = q := by
        rw [← Projectivization.mk_rep q]
        exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨v 1, hv.symm⟩).symm
      simp [p, hs]
    · rintro ⟨i, rfl⟩
      let t : T := idx.symm i
      change affinePoint (t : K) ∈ sectionPoints F L
      apply (match_point _ (affineVector_ne_zero _)).2
      rw [← hf]
      exact (Polynomial.mem_roots f_ne).1 (Multiset.mem_toFinset.1 t.property)
  obtain ⟨e, h₀, h₁, h₂, h₃⟩ := swapPairs K p hp
  let a := Projectivization.map e.toLinearMap e.injective
  have ha : Function.Injective a := Projectivization.map_injective _ e.injective
  have ha_in (q : Projectivization K (Fin 2 → K)) (hq : q ∈ Set.range p) :
      a q ∈ Set.range p := by
    obtain ⟨i, rfl⟩ := hq
    fin_cases i
    · exact ⟨1, h₀.symm⟩
    · exact ⟨0, h₁.symm⟩
    · exact ⟨3, h₂.symm⟩
    · exact ⟨2, h₃.symm⟩
  have ha_out (q : Projectivization K (Fin 2 → K)) (hq : a q ∈ Set.range p) :
      q ∈ Set.range p := by
    obtain ⟨i, hi⟩ := hq
    fin_cases i
    · exact ⟨1, ha (h₁.trans hi)⟩
    · exact ⟨0, ha (h₀.trans hi)⟩
    · exact ⟨3, ha (h₃.trans hi)⟩
    · exact ⟨2, ha (h₂.trans hi)⟩
  refine ⟨e, fun q => ?_, p 0, (exact_range (p 0)).2 ⟨0, rfl⟩, ?_⟩
  · rw [exact_range, exact_range]
    exact ⟨ha_out _, ha_in _⟩
  · rw [h₀]
    exact fun h => (by decide : (1 : Fin 4) ≠ 0) (hp h)
