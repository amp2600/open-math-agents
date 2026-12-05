import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-!
# MathOverflow 347823

Source: https://mathoverflow.net/questions/347823
Crosspost: https://math.stackexchange.com/questions/3053435

Both proposed assertions fail for smooth complex plane quartics. A smooth
plane quartic with trivial geometric automorphism group is given in the
generic examples of https://pmc.ncbi.nlm.nih.gov/articles/PMC12496290/.
Its line sections cannot be smooth with trivial automorphism group.

We express the obstruction for every quartic using its homogeneous evaluation
function F. Use coordinates L on a smooth line section with the point at
infinity outside the section. Restricting F to that line on the affine chart
then gives a separable polynomial f of degree four. The zero set is preserved
by a projective linear automorphism which moves one of its points.
-/

namespace OMA.S_mo_347823

def sectionPoints {K : Type} [Field K] (F : (Fin 3 → K) → K)
    (L : (Fin 2 → K) →ₗ[K] (Fin 3 → K)) :
    Set (Projectivization K (Fin 2 → K)) :=
  {p | F (L p.rep) = 0}

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K]
      (F : (Fin 3 → K) → K) (L : (Fin 2 → K) →ₗ[K] (Fin 3 → K)),
      Function.Injective L →
      (∀ c x, F (c • x) = c ^ 4 * F x) →
      F (L ![1, 0]) ≠ 0 →
      ∀ f : Polynomial K, (∀ t, f.eval t = F (L ![t, 1])) →
      f.natDegree = 4 → f.Separable →
      ∃ e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
        (∀ p, Projectivization.map e.toLinearMap e.injective p ∈ sectionPoints F L ↔
          p ∈ sectionPoints F L) ∧
        ∃ p ∈ sectionPoints F L, Projectivization.map e.toLinearMap e.injective p ≠ p := by
  sorry

end OMA.S_mo_347823
