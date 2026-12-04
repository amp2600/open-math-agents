import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# A family of torsors with nonisomorphic fibres

Source: https://mathoverflow.net/questions/86041
The Artin--Schreier family is the characteristic-two case of the classical
`z^p - z = xy` example for the nonproper étale Künneth formula. The
Artin--Schreier sequence is described in https://stacks.math.columbia.edu/tag/0A3J.

This addresses the first question with both bases affine lines. The functor of
points of the constant group of order two in characteristic two consists of
the idempotents under addition. A torsor can be described by the translation
condition on all test algebras and a finite faithfully flat algebra over which
the equation has a solution. The `x = 0` fibre has a section over the second
line, and the `x = 1` fibre does not. The two fibres cannot be isomorphic over
that line, even after forgetting the action.
-/

open Polynomial

namespace OMA.S_mo_86041

/-- Solutions of the characteristic-two Artin--Schreier equation. -/
abbrev Solutions (S : Type) [CommRing S] (a : S) : Type := {z : S // z ^ 2 - z = a}

/-- A test-algebra formulation of the constant group of order two acting by translation. -/
def IsTranslationTorsor (R : Type) [CommRing R] (a : R) : Prop :=
  (∀ (S : Type) [CommRing S] [Algebra R S],
    (∀ (z : Solutions S (algebraMap R S a)) (v : Solutions S 0),
      ((z : S) + (v : S)) ^ 2 - ((z : S) + (v : S)) = algebraMap R S a) ∧
    ∀ z z' : Solutions S (algebraMap R S a),
      ∃! v : Solutions S 0, (z' : S) = (z : S) + (v : S)) ∧
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
    Module.Finite R S ∧ Module.FaithfullyFlat R S ∧ Nonempty (Solutions S (algebraMap R S a))

/-- The equation on the fibre over the specified rational point of the first line. -/
abbrev Fibre (k : Type) [Field k] (a : (k[X])[X]) (x : k) : Type :=
  Solutions k[X] (a.eval (C x))

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
    ∃ (a : (k[X])[X]) (x x' : k),
      IsTranslationTorsor (k[X])[X] a ∧
      Nonempty (Fibre k a x) ∧ IsEmpty (Fibre k a x') := by
  sorry

end OMA.S_mo_86041
