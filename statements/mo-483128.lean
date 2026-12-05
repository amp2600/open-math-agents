import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# MathOverflow 483128

A single continuous self-map of the compact interval has arbitrarily
large fixed-point index on admissible open subsets. For an interior
interval with nonfixed endpoints, the one-dimensional Brouwer degree of
`x ↦ x - f x` is the indicator of negative displacement at the left
endpoint minus the same indicator at the right endpoint. The index on
a finite disjoint union of such intervals is the sum.

The interval is a compact absolute neighborhood retract and a finite
simplicial complex. Below, the strict separation and endpoint conditions
ensure that the indexed finite unions are admissible.
-/

open scoped BigOperators

namespace OMA.S_mo_483128

noncomputable def intervalIndex (f : ℝ → ℝ) (a b : ℝ) : ℤ :=
  (if a < f a then 1 else 0) - (if b < f b then 1 else 0)

theorem main : ∃ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc 0 1) ∧ Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
    ∀ n : ℕ, ∃ a b : Fin n → ℝ,
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 1 ∧ f (a i) ≠ a i ∧ f (b i) ≠ b i) ∧
      (∀ i j, i < j → b j < a i) ∧
      (∑ i, intervalIndex f (a i) (b i)) = (n : ℤ) := by
  sorry

end OMA.S_mo_483128
