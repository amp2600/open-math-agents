import OMAStatements.S_mo_265252
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
The four sign choices parameterize the fibers away from the branch locus.
Their squared radii vary continuously with both roots. The strict
inequalities at two diagonal root choices therefore persist on open sets.
-/

open OMA.S_mo_265252

private def signed (a : ℂ) (s : Bool) : ℂ := if s then -a else a

private def branch (p : ℂ × ℂ) (s : Bool × Bool) : ℂ × ℂ :=
  (signed p.1 s.1 - signed p.2 s.2, signed p.2 s.2)

private theorem signed_injective {a : ℂ} (ha : a ≠ 0) :
    Function.Injective (signed a) := by
  intro i j h
  cases i <;> cases j <;> try rfl
  · simp [signed] at h
    exact (ha (by linear_combination h / 2)).elim
  · simp [signed] at h
    exact (ha (by linear_combination -h / 2)).elim

private theorem signed_sq (a : ℂ) (s : Bool) : signed a s ^ 2 = a ^ 2 := by
  cases s <;> simp [signed]

private theorem of_sq_eq {z a : ℂ} (h : z ^ 2 = a ^ 2) : ∃ s, z = signed a s := by
  have hz : (z - a) * (z + a) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h | h
  · exact ⟨false, sub_eq_zero.mp h⟩
  · exact ⟨true, eq_neg_of_add_eq_zero_left h⟩

private theorem map_branch (p : ℂ × ℂ) (s : Bool × Bool) :
    mapPoint (branch p s) = squarePoint p := by
  simp [mapPoint, branch, squarePoint, signed_sq]

private def branchRadius (p : ℂ × ℂ) (s : Bool × Bool) : ℝ :=
  radiusSquared (branch p s)

private theorem branch_radius_continuous (s : Bool × Bool) :
    Continuous (fun p => branchRadius p s) := by
  have h₁ : Continuous (fun p : ℂ × ℂ => signed p.1 s.1) := by
    cases s.1
    · exact continuous_fst
    · exact continuous_fst.neg
  have h₂ : Continuous (fun p : ℂ × ℂ => signed p.2 s.2) := by
    cases s.2
    · exact continuous_snd
    · exact continuous_snd.neg
  exact (Complex.continuous_normSq.comp (h₁.sub h₂)).add (Complex.continuous_normSq.comp h₂)

private def signFiber (r : ℝ) (p : ℂ × ℂ) :=
  {s : Bool × Bool // branchRadius p s < r ^ 2}

private noncomputable def fiberEquiv (r : ℝ) (p : ℂ × ℂ) (hp₁ : p.1 ≠ 0)
    (hp₂ : p.2 ≠ 0) : signFiber r p ≃ BallFiber r (squarePoint p) :=
  Equiv.ofBijective
    (fun s => ⟨branch p s.1, map_branch p s.1, s.2⟩) (by
      constructor
      · intro s t h
        have hval := congrArg Subtype.val h
        have h₂ : signed p.2 s.1.2 = signed p.2 t.1.2 := congrArg Prod.snd hval
        have h₁ : signed p.1 s.1.1 = signed p.1 t.1.1 := by
          have hf := congrArg Prod.fst hval
          change signed p.1 s.1.1 - signed p.2 s.1.2 =
            signed p.1 t.1.1 - signed p.2 t.1.2 at hf
          rw [h₂, sub_left_inj] at hf
          exact hf
        exact Subtype.ext (Prod.ext (signed_injective hp₁ h₁) (signed_injective hp₂ h₂))
      · intro z
        have h₁ : (z.1.1 + z.1.2) ^ 2 = p.1 ^ 2 := congrArg Prod.fst z.2.1
        have h₂ : z.1.2 ^ 2 = p.2 ^ 2 := congrArg Prod.snd z.2.1
        obtain ⟨i, hi⟩ := of_sq_eq h₁
        obtain ⟨j, hj⟩ := of_sq_eq h₂
        have hb : branch p (i, j) = z.1 := by
          apply Prod.ext
          · change signed p.1 i - signed p.2 j = z.1.1
            rw [← hi, ← hj, add_sub_cancel_right]
          · exact hj.symm
        have hlt : branchRadius p (i, j) < r ^ 2 := by
          simpa only [branchRadius, hb] using z.2.2
        exact ⟨⟨(i, j), hlt⟩, Subtype.ext hb⟩)

private def good (r : ℝ) (pattern : Bool × Bool → Bool) : Set (ℂ × ℂ) :=
  {p | (p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
    ∀ s, if pattern s then branchRadius p s < r ^ 2 else r ^ 2 < branchRadius p s}

private theorem good_open (r : ℝ) (pattern : Bool × Bool → Bool) :
    IsOpen (good r pattern) := by
  unfold good
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter
  · exact (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  · apply isOpen_iInter_of_finite
    intro s
    cases h : pattern s
    · simpa [h] using isOpen_lt continuous_const (branch_radius_continuous s)
    · simpa [h] using isOpen_lt (branch_radius_continuous s) continuous_const

private def diagonal (t : ℝ) : ℂ × ℂ := (t, t)

private theorem diagonal_radius (t : ℝ) (s : Bool × Bool) :
    branchRadius (diagonal t) s = if s.1 = s.2 then t ^ 2 else 5 * t ^ 2 := by
  rcases s with ⟨i, j⟩
  cases i <;> cases j <;>
    simp [branchRadius, radiusSquared, branch, diagonal, signed, Complex.normSq_apply] <;>
    ring

private def sameSign (s : Bool × Bool) : Bool := decide (s.1 = s.2)

private theorem good_two (r : ℝ) (hr : 0 < r) : diagonal (r / 2) ∈ good r sameSign := by
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hn : (↑(r / 2) : ℂ) ≠ 0 := by
    intro h
    have : r / 2 = 0 := Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)
    linarith
  refine ⟨⟨hn, hn⟩, ?_⟩
  intro s
  by_cases hs : s.1 = s.2 <;>
    simp [sameSign, hs, diagonal_radius] <;>
    nlinarith

private theorem good_four (r : ℝ) (hr : 0 < r) :
    diagonal (r / 4) ∈ good r (fun _ => true) := by
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hn : (↑(r / 4) : ℂ) ≠ 0 := by
    intro h
    have : r / 4 = 0 := Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm)
    linarith
  refine ⟨⟨hn, hn⟩, ?_⟩
  intro s
  by_cases hs : s.1 = s.2 <;> simp [hs, diagonal_radius] <;> nlinarith

private theorem card_of_good (r : ℝ) (p : ℂ × ℂ) (pattern : Bool × Bool → Bool)
    (hp : p ∈ good r pattern) :
    Nat.card (BallFiber r (squarePoint p)) = Nat.card {s : Bool × Bool // pattern s = true} := by
  rw [← Nat.card_congr (fiberEquiv r p hp.1.1 hp.1.2)]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro s
  have hs := hp.2 s
  change branchRadius p s < r ^ 2 ↔ pattern s = true
  cases h : pattern s
  · have hgt : r ^ 2 < branchRadius p s := by simpa [h] using hs
    simp [not_lt.mpr hgt.le]
  · have hlt : branchRadius p s < r ^ 2 := by simpa [h] using hs
    simp [hlt]

private theorem same_sign_card : Nat.card {s : Bool × Bool // sameSign s = true} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem all_sign_card : Nat.card {s : Bool × Bool // (fun _ : Bool × Bool => true) s = true} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_265252.main := by
  intro D hD r hr
  obtain ⟨p, hp, hpD⟩ := hD.inter_open_nonempty (good r sameSign)
    (good_open r sameSign) ⟨diagonal (r / 2), good_two r hr⟩
  obtain ⟨q, hq, hqD⟩ := hD.inter_open_nonempty (good r (fun _ => true))
    (good_open r (fun _ => true)) ⟨diagonal (r / 4), good_four r hr⟩
  exact ⟨p, q, hpD, hqD, hp.1.1, hp.1.2, hq.1.1, hq.1.2,
    (card_of_good r p sameSign hp).trans same_sign_card,
    (card_of_good r q (fun _ => true) hq).trans all_sign_card⟩
