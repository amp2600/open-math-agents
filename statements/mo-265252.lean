import Mathlib.Analysis.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# MathOverflow 265252

Consider the finite flat projective map
`[w : u : v] ↦ [w² : (u + v)² : v²]` on the complex projective plane.
In the chart `w = 1` the Fubini–Study balls about `[1 : 0 : 0]` have
equations `‖u‖² + ‖v‖² < r²`, with `r` tending to zero with the radius.
A target of the form `(a², b²)` with both roots nonzero is in the smooth
locus. For its finite discrete fiber the zeroth Betti number in the ball
is the number of points there.

We express the counterexample by showing that the two counts occur at
the same arbitrary positive ball radius. The dense set of root choices
allows the target to be restricted to any nonempty Zariski open subset:
its inverse image under coordinatewise squaring is Euclidean dense.
-/

namespace OMA.S_mo_265252

def mapPoint (z : ℂ × ℂ) : ℂ × ℂ := ((z.1 + z.2) ^ 2, z.2 ^ 2)

def squarePoint (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 2, p.2 ^ 2)

def radiusSquared (z : ℂ × ℂ) : ℝ := Complex.normSq z.1 + Complex.normSq z.2

def BallFiber (r : ℝ) (y : ℂ × ℂ) :=
  {z : ℂ × ℂ // mapPoint z = y ∧ radiusSquared z < r ^ 2}

theorem main : ∀ (D : Set (ℂ × ℂ)), Dense D → ∀ r : ℝ, 0 < r →
    ∃ p q : ℂ × ℂ,
      p ∈ D ∧ q ∈ D ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧
        Nat.card (BallFiber r (squarePoint p)) = 2 ∧
        Nat.card (BallFiber r (squarePoint q)) = 4 := by
  sorry

end OMA.S_mo_265252
