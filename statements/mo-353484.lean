import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# MathOverflow 353484

Two continuous maps from the two-sphere to the plane refute the two
proposed patterns. The first has the unit square as its image and has
uncountable fibers throughout. The second has nonempty interior in its
image, while its odd finite multiplicity set consists of two points.
-/

namespace OMA.S_mo_353484

abbrev Sphere := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

def Fiber (f : Sphere → ℝ × ℝ) (q : ℝ × ℝ) := {p : Sphere // f p = q}

def fold (p : Sphere) : ℝ × ℝ := (p.1.1, p.1.2.1 ^ 2)

theorem main :
    (∃ f : Sphere → ℝ × ℝ, Continuous f ∧
      Set.range f = Set.Icc 0 1 ×ˢ Set.Icc 0 1 ∧
      ∀ q ∈ Set.range f, Uncountable (Fiber f q)) ∧
    (Continuous fold ∧ (interior (Set.range fold)).Nonempty ∧
      {q | Odd (Nat.card (Fiber fold q))} = {((1 : ℝ), (0 : ℝ)), (-1, 0)}) := by
  sorry

end OMA.S_mo_353484
