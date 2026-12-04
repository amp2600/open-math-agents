import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_263722

/--
The converse in MathOverflow 263722 fails even for a subterminal sheaf on
an affine scheme. On the spectrum of a countable product of copies of the
rationals there is an open set U which is not clopen, but the extension
by zero of its structure sheaf is the quasi-coherent ideal sheaf of J.

The sheaf of sets is the singleton on U extended by the empty set.
It is locally constant exactly when U is clopen. Its free module is
the extension by zero of the structure sheaf on U. Inside the ambient
structure sheaf the latter has stalk the unit ideal on U and zero
elsewhere. The two localization conditions express equality with the
quasi-coherent ideal sheaf of J, by equality of subsheaves on stalks.
-/
theorem main :
    ∃ (U : TopologicalSpace.Opens (PrimeSpectrum (ℕ → ℚ))) (J : Ideal (ℕ → ℚ)),
      ¬ IsClopen (U : Set (PrimeSpectrum (ℕ → ℚ))) ∧
      ∀ p : PrimeSpectrum (ℕ → ℚ),
        (p ∈ U → J.map (algebraMap (ℕ → ℚ) (Localization.AtPrime p.asIdeal)) = ⊤) ∧
        (p ∉ U → J.map (algebraMap (ℕ → ℚ) (Localization.AtPrime p.asIdeal)) = ⊥) := by
  sorry

end OMA.S_mo_263722
