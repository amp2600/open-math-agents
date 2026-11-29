import OMAReductions.R_Erdos367_erdos_367_parts_i_R2

/-!
# Erdos 367 (i), bridge step H1 of reduction R2

Write `P k n` for the product of `B 2 m` over `n ≤ m < n + k`.

* Every `B 2 m` is a product of positive prime powers, so `B 2 m ≥ 1`. Hence `P k n` is positive
  and monotone in `k`: `P k n ≤ P (max k 3) n`. The hypothesis for `max k 3 ≥ 3` therefore gives,
  for every `r ≥ 1`, eventually `(P k n) ^ r ≤ n ^ (2 r + 1)`.
* Exponent: set `e n = max 0 (log (P k n) / log n - 2)`. For `n ≥ 2` we have `log n > 0` and
  `log (P k n) ≤ (2 + e n) log n`, so `P k n = exp (log P) ≤ exp ((2 + e n) log n) = n ^ (2 + e n)`.
* Little-o: given `c > 0`, pick `r > 1 / c`. Eventually `r log P ≤ (2 r + 1) log n`, so
  `log P / log n ≤ 2 + 1 / r < 2 + c`, whence `0 ≤ e n ≤ c`.
-/

open Filter Asymptotics

namespace OMAProof.E367i

/-- The product of the 2-full parts over `[n, n + k)`. -/
def P (k n : ℕ) : ℕ := ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m

theorem B_pos (m : ℕ) : 0 < Erdos367.B 2 m := by
  unfold Erdos367.B
  apply Finset.prod_pos
  intro i hi
  rw [Finset.mem_filter, Nat.support_factorization] at hi
  exact pow_pos (Nat.pos_of_mem_primeFactors hi.1) _

theorem P_pos (k n : ℕ) : 0 < P k n :=
  Finset.prod_pos (fun i _ => B_pos i)

theorem P_mono (n k K : ℕ) (hkK : k ≤ K) : P k n ≤ P K n := by
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · exact Finset.Ico_subset_Ico le_rfl (by omega)
  · intro i _ _
    exact B_pos i

end OMAProof.E367i

open OMAProof.E367i in
theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R2.H1 := by
  intro h k hk
  have hbound : ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P k n ^ r ≤ n ^ (2 * r + 1) := by
    intro r hr
    obtain ⟨N, hN⟩ := h (max k 3) (le_max_right _ _) r hr
    exact ⟨N, fun n hn =>
      le_trans (Nat.pow_le_pow_left (P_mono n k (max k 3) (le_max_left _ _)) r) (hN n hn)⟩
  refine ⟨fun n => max 0 (Real.log (P k n) / Real.log n - 2), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨N, hN⟩ := hbound (⌈1 / c⌉₊ + 1) (by omega)
    rw [Filter.eventually_atTop]
    refine ⟨max N 2, fun n hn => ?_⟩
    have hn1 : N ≤ n := le_of_max_le_left hn
    have hn2 : 2 ≤ n := le_of_max_le_right hn
    have key := hN n hn1
    have hrR : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (1 / c)]
    have hr0 : (0 : ℝ) < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by positivity
    have hrc : 1 < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * c := by
      rwa [div_lt_iff₀ hc] at hrR
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    have hPR : (0 : ℝ) < P k n := by exact_mod_cast P_pos k n
    have hkeyR : ((P k n : ℕ) : ℝ) ^ (⌈1 / c⌉₊ + 1) ≤ (n : ℝ) ^ (2 * (⌈1 / c⌉₊ + 1) + 1) := by
      exact_mod_cast key
    have hlog : ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * Real.log (P k n) ≤
        ((2 * (⌈1 / c⌉₊ + 1) + 1 : ℕ) : ℝ) * Real.log n := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) hkeyR
    have hlog' : ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * Real.log (P k n) ≤
        (2 * ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) + 1) * Real.log n := by
      have h1 : ((2 * (⌈1 / c⌉₊ + 1) + 1 : ℕ) : ℝ) = 2 * ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [h1] at hlog
      exact hlog
    have hdiv : Real.log (P k n) / Real.log n - 2 ≤ c := by
      rw [sub_le_iff_le_add, div_le_iff₀ hlogn]
      have h3 : ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * Real.log (P k n) ≤
          ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) * ((c + 2) * Real.log n) := by
        nlinarith [mul_lt_mul_of_pos_right hrc hlogn]
      exact le_of_mul_le_mul_left h3 hr0
    simp only [Pi.one_apply, norm_one, mul_one]
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hc.le hdiv
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    change ((P k n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + max 0 (Real.log (P k n) / Real.log n - 2))
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    have hPR : (0 : ℝ) < P k n := by exact_mod_cast P_pos k n
    rw [Real.rpow_def_of_pos hn0]
    calc ((P k n : ℕ) : ℝ) = Real.exp (Real.log (P k n)) := (Real.exp_log hPR).symm
      _ ≤ Real.exp (Real.log n * (2 + max 0 (Real.log (P k n) / Real.log n - 2))) := by
        apply Real.exp_le_exp.mpr
        have h1 : Real.log (P k n) / Real.log n ≤
            2 + max 0 (Real.log (P k n) / Real.log n - 2) := by
          have := le_max_right 0 (Real.log (P k n) / Real.log n - 2)
          linarith
        have h2 := (div_le_iff₀ hlogn).mp h1
        rw [mul_comm]
        exact h2
