import OMAStatements.S_mo_483128
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
The displacement has decreasing amplitude near zero and alternating
signs at explicit reciprocal arguments. Each selected interval has
index one.
-/

open scoped BigOperators
open OMA.S_mo_483128

private noncomputable def osc (x : ℝ) : ℝ := x - x * (1 - x) * Real.sin x⁻¹

private theorem osc_continuous : Continuous osc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨min 1 (ε / 3), lt_min (by norm_num) (by linarith), ?_⟩
    intro y hy
    have habs : |y| < min 1 (ε / 3) := by
      simpa only [Real.dist_eq, sub_zero] using hy
    have h₁ : |y| < 1 := habs.trans_le (min_le_left _ _)
    have hε' : |y| < ε / 3 := habs.trans_le (min_le_right _ _)
    have h₂ : |1 - y| ≤ 2 := calc
      |1 - y| ≤ |(1 : ℝ)| + |y| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith
    have hprod : |y * (1 - y) * Real.sin y⁻¹| ≤ 2 * |y| := by
      rw [abs_mul, abs_mul]
      calc
        |y| * |1 - y| * |Real.sin y⁻¹| ≤ |y| * |1 - y| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ 2 * |y| := by
          rw [mul_one, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    simp only [Real.dist_eq, osc, zero_mul, sub_zero]
    exact (abs_sub _ _).trans_lt (by linarith)
  · unfold osc
    exact continuousAt_id.sub ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul
      (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx)))

private theorem osc_maps : Set.MapsTo osc (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := hx
  have hpos : 0 ≤ x * (1 - x) := mul_nonneg hx₀ (sub_nonneg.mpr hx₁)
  have hhigh := mul_le_mul_of_nonneg_left (Real.sin_le_one x⁻¹) hpos
  have hlow := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x⁻¹) hpos
  change 0 ≤ osc x ∧ osc x ≤ 1
  unfold osc
  exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg (1 - x)]⟩

private noncomputable def leftArg (n : ℕ) : ℝ := 3 * Real.pi / 2 + n * (2 * Real.pi)

private noncomputable def rightArg (n : ℕ) : ℝ := Real.pi / 2 + n * (2 * Real.pi)

private theorem right_arg_gt_one (n : ℕ) : 1 < rightArg n := by
  unfold rightArg
  have hprod : 0 ≤ (n : ℝ) * (2 * Real.pi) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.pi_pos])
  linarith [Real.pi_gt_three]

private theorem arg_order (n : ℕ) : rightArg n < leftArg n := by
  unfold rightArg leftArg
  linarith [Real.pi_pos]

private theorem arg_separation {i j : ℕ} (h : i < j) : leftArg i < rightArg j := by
  unfold leftArg rightArg
  have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
  have hmul := mul_le_mul_of_nonneg_right hcast (show 0 ≤ 2 * Real.pi by linarith [Real.pi_pos])
  nlinarith [Real.pi_pos]

private theorem sin_left_arg (n : ℕ) : Real.sin (leftArg n) = -1 := by
  rw [leftArg, Real.sin_add_nat_mul_two_pi]
  have h : 3 * Real.pi / 2 = -(Real.pi / 2) + (1 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

private theorem sin_right_arg (n : ℕ) : Real.sin (rightArg n) = 1 := by
  rw [rightArg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem OMA.solution : type_of% @OMA.S_mo_483128.main := by
  refine ⟨osc, osc_continuous.continuousOn, osc_maps, ?_⟩
  intro n
  let a : Fin n → ℝ := fun i => (leftArg i)⁻¹
  let b : Fin n → ℝ := fun i => (rightArg i)⁻¹
  have har (i : Fin n) : 1 < leftArg i := (right_arg_gt_one i).trans (arg_order i)
  have ha0 (i : Fin n) : 0 < a i := inv_pos.mpr (zero_lt_one.trans (har i))
  have hb0 (i : Fin n) : 0 < b i := inv_pos.mpr (zero_lt_one.trans (right_arg_gt_one i))
  have hab (i : Fin n) : a i < b i :=
    (inv_lt_inv₀ (zero_lt_one.trans (har i)) (zero_lt_one.trans (right_arg_gt_one i))).mpr
      (arg_order i)
  have hb1 (i : Fin n) : b i < 1 := by
    simpa only [inv_one] using
      (inv_lt_inv₀ (zero_lt_one.trans (right_arg_gt_one i)) zero_lt_one).mpr (right_arg_gt_one i)
  have hleft (i : Fin n) : a i < osc (a i) := by
    have hsin : Real.sin (a i)⁻¹ = -1 := by simpa only [a, inv_inv] using sin_left_arg i
    have hpos : 0 < a i * (1 - a i) := mul_pos (ha0 i) (sub_pos.mpr ((hab i).trans (hb1 i)))
    unfold osc
    rw [hsin, mul_neg_one]
    linarith
  have hright (i : Fin n) : osc (b i) < b i := by
    have hsin : Real.sin (b i)⁻¹ = 1 := by simpa only [b, inv_inv] using sin_right_arg i
    have hpos : 0 < b i * (1 - b i) := mul_pos (hb0 i) (sub_pos.mpr (hb1 i))
    unfold osc
    rw [hsin, mul_one]
    linarith
  refine ⟨a, b, fun i => ⟨ha0 i, hab i, hb1 i, (hleft i).ne', (hright i).ne⟩, ?_, ?_⟩
  · intro i j hij
    exact (inv_lt_inv₀ (zero_lt_one.trans (right_arg_gt_one j)) (zero_lt_one.trans (har i))).mpr
      (arg_separation hij)
  · have hi (i : Fin n) : intervalIndex osc (a i) (b i) = 1 := by
      simp [intervalIndex, hleft i, (hright i).not_gt]
    simp [hi]
