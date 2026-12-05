import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace OMA.S_mo_338597

noncomputable section

abbrev A := PowerSeries ℚ
abbrev t : A := PowerSeries.X
abbrev L := Localization.Away t
abbrev B := A × L

/-- The first-component projection, corresponding to the inclusion of an
open and closed subscheme into the spectrum of the product ring. -/
def project : B →ₐ[A] A := AlgHom.fst A A L

abbrev m : Ideal A := IsLocalRing.maximalIdeal A
abbrev mB : Ideal B := m.map (algebraMap A B)

/-- The homomorphism on the coordinate rings of the special fibres. -/
def specialMap : B ⧸ mB →+* A ⧸ m :=
  Ideal.quotientMap m project.toRingHom <| Ideal.map_le_iff_le_comap.mpr fun _ h => h

/--
Negative answer to the dense-open alternative in MathOverflow 338597.
Both total spaces in this affine deformation are finite type and flat
over the Noetherian local ring A. The morphism is finite and its special
fibre is an isomorphism of affine points over the residue field. However,
its image is not dense, so it cannot give an isomorphism on dense open
subsets. The question's nonempty-open alternative is separate.
-/
theorem main :
    IsLocalRing A ∧ IsNoetherianRing A ∧
    Algebra.FiniteType A B ∧ Algebra.FiniteType A A ∧
    Module.Flat A B ∧ Module.Flat A A ∧ project.toRingHom.Finite ∧
    Function.Bijective specialMap ∧
    ¬ Dense (Set.range (PrimeSpectrum.comap project.toRingHom)) := by
  sorry

end

end OMA.S_mo_338597
