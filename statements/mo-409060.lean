import Mathlib

/-!
# Internal groups in sets

Source: https://mathoverflow.net/questions/409060
Credit: @amp2600

The source asks whether internal groups in sets give the ordinary category of
groups up to equivalence. Here `Type u` carries its standard cartesian monoidal
structure, and `GrpCat` is the category of groups in the same universe.
-/

open CategoryTheory

universe u

namespace OMA.S_mo_409060

theorem main : Nonempty (Grp (Type u) ≌ GrpCat.{u}) := by
  sorry

end OMA.S_mo_409060
