import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Hochschild homology of the invariant ring of a torus

Source: https://mathoverflow.net/questions/509933

Take simultaneous inversion on the two-dimensional complex torus. In degree
one, Hochschild homology of a commutative algebra is its module of Kähler
differentials. In the logarithmic basis on the torus, the image of pullback
from the invariant ring is spanned by pairs of logarithmic derivatives of
invariant Laurent polynomials. An invariant form has anti-invariant coefficients
and need not be in that image.

In degree zero, Hochschild homology is the additive quotient by commutators.
For the commutative invariant ring this is the invariant ring itself. For
the skew group algebra its quotient has nonzero torsion over the invariant
ring, which acts through the center.
-/

noncomputable section

namespace OMA.S_mo_509933

abbrev Exponents := ℤ × ℤ
abbrev Laurent := AddMonoidAlgebra ℂ Exponents

def invertExponent : Exponents →+ Exponents where
  toFun e := -e
  map_zero' := neg_zero
  map_add' _ _ := neg_add _ _

def invert : Laurent →ₐ[ℂ] Laurent :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ invertExponent

def Invariants : Subalgebra ℂ Laurent :=
  AlgHom.equalizer invert (AlgHom.id ℂ Laurent)

def weightX : Exponents →+ ℂ where
  toFun e := e.1
  map_zero' := by simp
  map_add' _ _ := by simp

def weightY : Exponents →+ ℂ where
  toFun e := e.2
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Sends the monomial of exponent e to that monomial times the weight of e. -/
def logarithmicDerivative (w : Exponents →+ ℂ) : Laurent →ₗ[ℂ] Laurent :=
  (Finsupp.lsum ℂ fun e =>
    LinearMap.id.smulRight (AddMonoidAlgebra.single e (w e))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

def gradient (a : Laurent) : Laurent × Laurent :=
  (logarithmicDerivative weightX a, logarithmicDerivative weightY a)

def pullback : Submodule Invariants (Laurent × Laurent) :=
  Submodule.span Invariants (Set.range fun a : Invariants => gradient (a : Laurent))

/-- The two coefficients of (a + bσ)(c + dσ) with σ acting by inversion. -/
def skewMul (x y : Laurent × Laurent) : Laurent × Laurent :=
  (x.1 * y.1 + x.2 * invert y.2, x.1 * y.2 + x.2 * invert y.1)

def commutators : Submodule Invariants (Laurent × Laurent) :=
  Submodule.span Invariants {z | ∃ x y, z = skewMul x y - skewMul y x}

abbrev SkewHHZero := (Laurent × Laurent) ⧸ commutators

theorem main :
    (∃ u : Laurent × Laurent, invert u.1 = -u.1 ∧ invert u.2 = -u.2 ∧
      u ∉ pullback) ∧
    (∃ a : Invariants, a ≠ 0 ∧ ∃ c : SkewHHZero, c ≠ 0 ∧ a • c = 0) := by
  sorry

end OMA.S_mo_509933
