import Mathlib.Algebra.Order.Field.Rat

/-!
# OEIS A089574 as first differences

R. J. Mathar's comment in OEIS A089574 identifies this sequence with the
first differences of Simon Plouffe's polynomial formula for A006468.
We use the sum of A000330, shifted A006011, and shifted A034263 given
in A089574 as an independent formula for its terms.

Sources: https://oeis.org/A089574 and https://oeis.org/A006468
-/

namespace OMA.S_oeis_a089574

/-- The formula for A089574, with the shifts from its OEIS entry. -/
def a089574 (n : ℚ) : ℚ :=
  n * (n + 1) * (2 * n + 1) / 6 +
    (n + 1)^2 * ((n + 1)^2 - 1) / 4 +
    n * (n + 1) * (n + 2) * (n + 3) * (4 * (n - 1) + 5) / 120

/-- The polynomial in the OEIS entry for A006468, extended by zero at index zero. -/
def a006468Polynomial (n : ℚ) : ℚ :=
  n * (n + 1) * (n + 2) * (2 * n^3 + 33 * n^2 + 142 * n + 123) / 360

theorem main : ∀ n : ℕ, 1 ≤ n →
    a089574 n = a006468Polynomial n - a006468Polynomial ((n : ℚ) - 1) := by
  sorry

end OMA.S_oeis_a089574
