import OMAStatements.S_mo_86041
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_86041

namespace OMA.MO86041

noncomputable section

variable (k : Type) [Field k] [CharP k 2]

private abbrev CoordinateRing := (k[X])[X]

private def parameter : CoordinateRing k := X * C X

private theorem translations (S : Type) [CommRing S] [Algebra (CoordinateRing k) S] :
    ∀ x y : S, (x + y) ^ 2 - (x + y) = (x ^ 2 - x) + (y ^ 2 - y) := by
  have hk : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hR : (2 : CoordinateRing k) = 0 := by
    let C₂ : k →+* CoordinateRing k := C.comp C
    change ((2 : ℕ) : CoordinateRing k) = 0
    rw [← map_natCast C₂, show ((2 : ℕ) : k) = 0 from hk, map_zero]
  have hS : (2 : S) = 0 := by
    change ((2 : ℕ) : S) = 0
    rw [← map_natCast (algebraMap (CoordinateRing k) S),
      show ((2 : ℕ) : CoordinateRing k) = 0 from hR, map_zero]
  intro x y
  calc
    (x + y) ^ 2 - (x + y) = (x ^ 2 - x) + (y ^ 2 - y) + 2 * x * y := by ring
    _ = _ := by rw [hS, zero_mul, zero_mul, add_zero]

private theorem torsor : IsTranslationTorsor (CoordinateRing k) (parameter k) := by
  constructor
  · intro S _ _
    constructor
    · intro z v
      rw [translations k, z.property, v.property, add_zero]
    · intro z z'
      let difference : S := (z' : S) - (z : S)
      have hsum : (z : S) + difference = z' := by dsimp [difference]; ring
      have hz := translations k S (z : S) difference
      rw [hsum, z.property, z'.property] at hz
      have hzero : difference ^ 2 - difference = 0 := by
        exact add_left_cancel (hz.symm.trans (add_zero _).symm)
      refine ⟨⟨difference, hzero⟩, hsum.symm, ?_⟩
      intro v hv
      apply Subtype.ext
      exact add_left_cancel (hv.symm.trans hsum.symm)
  · let f : (CoordinateRing k)[X] := X ^ 2 - (X + C (parameter k))
    have hm : f.Monic := by
      exact monic_X_pow_sub (by rw [degree_X_add_C]; decide)
    have hd : f.natDegree = 2 := by
      change (X ^ 2 - (X + C (parameter k))).natDegree = 2
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp
    have hn : Nontrivial (AdjoinRoot f) :=
      AdjoinRoot.nontrivial _ (by rw [degree_eq_natDegree hm.ne_zero, hd]; decide)
    have : Module.Free (CoordinateRing k) (AdjoinRoot f) := hm.free_adjoinRoot
    refine ⟨AdjoinRoot f, inferInstance, inferInstance, hm.finite_adjoinRoot, inferInstance, ?_⟩
    refine ⟨⟨AdjoinRoot.root f, ?_⟩⟩
    have hr := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_C] at hr
    rw [AdjoinRoot.algebraMap_eq]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_zero.mp hr).trans (add_comm _ _))

omit [CharP k 2] in
private theorem noSection : IsEmpty (Fibre k (parameter k) 1) := by
  constructor
  intro z
  have hz : (z : k[X]) ^ 2 - (z : k[X]) = X := by
    simpa [Fibre, parameter] using z.property
  by_cases hd : (z : k[X]).natDegree = 0
  · have hc := eq_C_of_natDegree_le_zero hd.le
    change (z : k[X]) = C ((z : k[X]).coeff 0) at hc
    rw [hc, ← map_pow, ← map_sub] at hz
    exact X_ne_C _ hz.symm
  · have hl : (z : k[X]).natDegree < ((z : k[X]) ^ 2).natDegree := by
      rw [natDegree_pow]
      omega
    have hdegree := natDegree_sub_eq_left_of_natDegree_lt hl
    rw [hz, natDegree_X, natDegree_pow] at hdegree
    omega

end

end OMA.MO86041

theorem OMA.solution : type_of% @OMA.S_mo_86041.main := by
  intro k _ _ _
  refine ⟨OMA.MO86041.parameter k, 0, 1, OMA.MO86041.torsor k, ?_, OMA.MO86041.noSection k⟩
  exact ⟨⟨0, by simp [OMA.MO86041.parameter]⟩⟩
