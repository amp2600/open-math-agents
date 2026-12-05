import OMAStatements.S_mo_509933
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace MO509933

open OMA.S_mo_509933
open AddMonoidAlgebra

private def evalOne : Laurent →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ Exponents (1 : Multiplicative Exponents →* ℂ)

private theorem evalOne_single (e : Exponents) (c : ℂ) :
    evalOne (single e c) = c := by
  simp [evalOne, AddMonoidAlgebra.lift_single]

private theorem invert_single (e : Exponents) (c : ℂ) :
    invert (single e c) = single (-e) c := by
  simp [invert, invertExponent, AddMonoidAlgebra.mapDomain_single]

private theorem evalOne_invert (x : Laurent) : evalOne (invert x) = evalOne x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single e c => rw [invert_single, evalOne_single, evalOne_single]

private theorem derivative_single (w : Exponents →+ ℂ) (e : Exponents) (c : ℂ) :
    logarithmicDerivative w (single e c) = single e (c * w e) := by
  change Finsupp.lsum ℂ (fun e => LinearMap.id.smulRight (single e (w e)))
    (Finsupp.single e c) = _
  rw [Finsupp.lsum_single]
  simp [Algebra.smul_def]

private def moment (w : Exponents →+ ℂ) : Laurent →ₗ[ℂ] ℂ :=
  evalOne.toLinearMap.comp (logarithmicDerivative w)

private theorem moment_single (w : Exponents →+ ℂ) (e : Exponents) (c : ℂ) :
    moment w (single e c) = c * w e := by
  change evalOne (logarithmicDerivative w (single e c)) = _
  rw [derivative_single, evalOne_single]

private theorem moment_mul (w : Exponents →+ ℂ) (a b : Laurent) :
    moment w (a * b) = moment w a * evalOne b + evalOne a * moment w b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [add_mul, map_add, hp, hq]
    ring
  | single e c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [mul_add, map_add, hp, hq]
      ring
    | single f d => simp only [single_mul_single, moment_single, evalOne_single, map_add]; ring

private theorem moment_invert (w : Exponents →+ ℂ) (a : Laurent) :
    moment w (invert a) = -moment w a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq, add_comm]
  | single e c => simp [invert_single, moment_single]

private theorem moment_invariant (w : Exponents →+ ℂ) (a : Invariants) :
    moment w (a : Laurent) = 0 := by
  have fixed : invert (a : Laurent) = a := a.property
  have h := moment_invert w (a : Laurent)
  rw [fixed] at h
  linear_combination h / 2

private theorem mixed_moments (a : Laurent) :
    moment weightX (logarithmicDerivative weightY a) =
      moment weightY (logarithmicDerivative weightX a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single e c => simp only [derivative_single, moment_single]; ring

private def curl (u : Laurent × Laurent) : ℂ :=
  moment weightX u.2 - moment weightY u.1

private theorem curl_zero (u : Laurent × Laurent) (hu : u ∈ pullback) :
    curl u = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, rfl⟩
    simp [curl, gradient, mixed_moments]
  · simp [curl]
  · intro p q _ _ hp hq
    change moment weightX (p.2 + q.2) - moment weightY (p.1 + q.1) = 0
    unfold curl at hp hq
    rw [map_add, map_add]
    linear_combination hp + hq
  · intro a p _ hp
    change moment weightX ((a : Laurent) * p.2) -
      moment weightY ((a : Laurent) * p.1) = 0
    rw [moment_mul, moment_mul, moment_invariant, moment_invariant]
    simp only [zero_mul, zero_add, ← mul_sub]
    exact mul_eq_zero_of_right _ hp

private def direction : Exponents := (1, 0)

private def oddCoordinate : Laurent := single direction 1 - single (-direction) 1

private theorem odd_invert : invert oddCoordinate = -oddCoordinate := by
  simp [oddCoordinate, invert_single, neg_sub]

private theorem odd_curl : curl (0, oddCoordinate) = 2 := by
  simp [curl, oddCoordinate, moment_single, weightX, direction]
  norm_num

private def invariantSquare : Invariants :=
  ⟨oddCoordinate * oddCoordinate + oddCoordinate * oddCoordinate, by
    change invert (oddCoordinate * oddCoordinate + oddCoordinate * oddCoordinate) = _
    simp [odd_invert]⟩

private theorem square_ne : invariantSquare ≠ 0 := by
  intro h
  have hc := congrArg (fun a : Invariants =>
    (a : Laurent).coeff (2, 0)) h
  norm_num [invariantSquare, oddCoordinate, direction, sub_mul, mul_sub, single_mul_single] at hc

private theorem trace_zero (u : Laurent × Laurent) (hu : u ∈ commutators) :
    evalOne u.2 = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, b, rfl⟩
    change evalOne (a.1 * b.2 + a.2 * invert b.1 - (b.1 * a.2 + b.2 * invert a.1)) = 0
    simp only [map_sub, map_add, map_mul, evalOne_invert]
    ring
  · simp
  · intro a b _ _ ha hb
    change evalOne (a.2 + b.2) = 0
    simp [ha, hb]
  · intro a p _ hp
    change evalOne ((a : Laurent) * p.2) = 0
    simp [hp]

private theorem nonzero_class :
    (Submodule.Quotient.mk (p := commutators) ((0, 1) : Laurent × Laurent)) ≠ 0 := by
  intro hz
  have hall := trace_zero (0, 1) ((Submodule.Quotient.mk_eq_zero _).1 hz)
  simp at hall


end MO509933

open OMA.S_mo_509933 MO509933 in
theorem OMA.solution : type_of% @OMA.S_mo_509933.main := by
  constructor
  · refine ⟨(0, oddCoordinate), by simp, odd_invert, ?_⟩
    intro hin
    have h := curl_zero (0, oddCoordinate) hin
    rw [odd_curl] at h
    norm_num at h
  · refine ⟨invariantSquare, square_ne, Submodule.Quotient.mk (0, 1), nonzero_class, ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero _).2
    apply Submodule.subset_span
    refine ⟨(oddCoordinate, 0), (0, oddCoordinate), ?_⟩
    change (((invariantSquare : Laurent) * 0), ((invariantSquare : Laurent) * 1)) = _
    apply Prod.ext <;> simp [skewMul, invariantSquare, odd_invert, sub_neg_eq_add]
