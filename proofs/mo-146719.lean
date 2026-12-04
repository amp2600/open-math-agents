import OMAStatements.S_mo_146719
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
The localization comparison on the principal open D(2) has a single power of 2
as a common denominator for every sequence in its image. Choosing the coordinate
just beyond that power in the sequence 1, 1/2, 1/4, … forces an integer to be 1/2.
-/

namespace OMA.S_mo_146719

private noncomputable def inverseTwo : OpenRing :=
  IsLocalization.Away.invSelf (2 : ℤ)

private noncomputable def toRat : OpenRing →+* ℚ :=
  IsLocalization.Away.lift (g := algebraMap ℤ ℚ) (2 : ℤ)
    (by exact (show (2 : ℚ) ≠ 0 by norm_num).isUnit)

@[simp] private theorem toRat_algebraMap (z : ℤ) :
    toRat (algebraMap ℤ OpenRing z) = (z : ℚ) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem toRat_inverseTwo : toRat inverseTwo = (2 : ℚ)⁻¹ := by
  have h := congrArg toRat (IsLocalization.Away.mul_invSelf (S := OpenRing) (2 : ℤ))
  change toRat (algebraMap ℤ OpenRing 2 * inverseTwo) = toRat 1 at h
  simp only [map_mul, map_one, toRat_algebraMap, Int.cast_ofNat] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem comparison_smul (f : ℕ → ℤ) (s : PowersOfTwo) :
    (s : ℤ) • comparison (LocalizedModule.mk f s) = includeIntegerSequences f := by
  let units : ∀ t : PowersOfTwo, IsUnit (algebraMap ℤ (Module.End ℤ (ℕ → OpenRing)) (t : ℤ)) :=
    fun t => ⟨denominatorAction t, rfl⟩
  have h : comparison (LocalizedModule.mk f s) = (units s).unit⁻¹.val (includeIntegerSequences f) :=
    LocalizedModule.lift_mk PowersOfTwo includeIntegerSequences units f s
  rw [h]
  exact Module.End.isUnit_apply_inv_apply_of_isUnit (units s) _

private theorem inverse_powers_not_in_range :
    (fun n : ℕ => inverseTwo ^ n) ∉ Set.range comparison := by
  rintro ⟨x, hx⟩
  induction x using LocalizedModule.induction_on with
  | _ f s =>
    obtain ⟨k, hk⟩ := s.property
    have hscale := comparison_smul f s
    rw [hx, ← hk] at hscale
    have hc := congrFun hscale (k + 1)
    change (2 : ℤ) ^ k • inverseTwo ^ (k + 1) = algebraMap ℤ OpenRing (f (k + 1)) at hc
    rw [zsmul_eq_mul] at hc
    have hrat := congrArg toRat hc
    simp only [map_mul, map_pow, toRat_algebraMap, toRat_inverseTwo, Int.cast_pow,
      Int.cast_ofNat] at hrat
    have hcancel : (2 : ℚ) ^ k * ((2 : ℚ)⁻¹) ^ (k + 1) = (2 : ℚ)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hTwo : toRat (2 : OpenRing) = 2 := map_ofNat toRat 2
    rw [hTwo, hcancel] at hrat
    have hz : (2 : ℤ) * f (k + 1) = 1 := by
      exact_mod_cast (show (2 : ℚ) * (f (k + 1) : ℚ) = 1 by rw [← hrat]; norm_num)
    omega

end OMA.S_mo_146719

open OMA.S_mo_146719 in
theorem OMA.solution : type_of% @OMA.S_mo_146719.main := by
  intro h
  exact inverse_powers_not_in_range (h _)
