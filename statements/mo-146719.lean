import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localization of sheaf Hom on an affine scheme

Source: https://mathoverflow.net/questions/146719
Counterexample: https://mathoverflow.net/questions/146719#comment378325_146719

In degree zero the sheaf comparison in the second question is a localization map on
each principal open. Use the countably generated free module over the integers and
take the target module to be the ring. Hom from this free module is described by the
sequence of values on its basis. On the principal open where 2 is invertible, the
comparison therefore localizes a product of integer modules and maps it into the
product of the localized rings. We state that this comparison fails to be surjective.
-/

namespace OMA.S_mo_146719

abbrev PowersOfTwo := Submonoid.powers (2 : ℤ)

abbrev OpenRing := Localization.Away (2 : ℤ)

noncomputable def includeIntegerSequences : (ℕ → ℤ) →ₗ[ℤ] (ℕ → OpenRing) :=
  ({ toFun := fun f n => algebraMap ℤ OpenRing (f n)
     map_zero' := funext fun _ => map_zero _
     map_add' := fun f g => funext fun n => map_add _ (f n) (g n) } :
      (ℕ → ℤ) →+ (ℕ → OpenRing)).toIntLinearMap

noncomputable def denominatorAction (s : PowersOfTwo) : (Module.End ℤ (ℕ → OpenRing))ˣ := by
  let u := (IsLocalization.map_units OpenRing s).unit
  have hu : (u : OpenRing) = ((s : ℤ) : OpenRing) := by
    calc
      _ = algebraMap ℤ OpenRing (s : ℤ) := (IsLocalization.map_units OpenRing s).unit_spec
      _ = _ := by simpa only [Int.cast_id] using map_intCast (algebraMap ℤ OpenRing) (s : ℤ)
  let inverseAction : Module.End ℤ (ℕ → OpenRing) :=
    ({ toFun := fun f n => (↑u⁻¹ : OpenRing) * f n
       map_zero' := funext fun _ => mul_zero _
       map_add' := fun f g => funext fun n => mul_add _ (f n) (g n) } :
        (ℕ → OpenRing) →+ (ℕ → OpenRing)).toIntLinearMap
  refine ⟨algebraMap ℤ _ (s : ℤ), inverseAction, ?_, ?_⟩
  · ext f n
    change (s : ℤ) • ((↑u⁻¹ : OpenRing) * f n) = f n
    rw [zsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  · ext f n
    change (↑u⁻¹ : OpenRing) * ((s : ℤ) • f n) = f n
    rw [zsmul_eq_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]

noncomputable def comparison :
    LocalizedModule PowersOfTwo (ℕ → ℤ) → (ℕ → OpenRing) :=
  ⇑(LocalizedModule.lift PowersOfTwo includeIntegerSequences (fun s => ⟨denominatorAction s, rfl⟩))

theorem main : ¬ Function.Surjective comparison := by
  sorry

end OMA.S_mo_146719

