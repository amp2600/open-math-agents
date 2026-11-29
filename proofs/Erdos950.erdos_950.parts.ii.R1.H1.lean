import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1

/-!
# Erdos 950 (ii), bridge step H1

We show that unboundedness (along arbitrarily large `n`) of the rational prime-shift sums of
`H2` gives `limsup f = ⊤` in `EReal`.

* Reindexing: `f n = sum over p < n prime of 1 / (n - p)` equals the sum over shifts
  `d = n - p` in `[1, n]` with `n - d` prime of `1 / d` (bijection `p ↦ n - p`).
* For a real `y`, put `M = ⌈y⌉₊ + 1 > y`. The hypothesis gives, beyond every `N`, some `n` with
  `M ≤ f n`, so `M ≤ f n` holds frequently, hence `y < M ≤ limsup f`. As `y` is arbitrary,
  `limsup f = ⊤`.
-/

open Filter

namespace OMAProof.E950ii

theorem f_eq (n : ℕ) :
    Erdos950.f n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℝ) / (d : ℝ) := by
  unfold Erdos950.f
  apply Finset.sum_nbij' (fun p => n - p) (fun d => n - d)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_sub_self hp.1.le]
    exact Nat.prime_iff.mpr hp.2
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_iff.mp hd.2⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    show n - (n - p) = p
    omega
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    show n - (n - d) = d
    omega
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    show (1 : ℝ) / ((n : ℝ) - p) = 1 / ((n - p : ℕ) : ℝ)
    rw [Nat.cast_sub hp.1.le]

end OMAProof.E950ii

open OMAProof.E950ii in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R1.H1 := by
  intro h
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hlt : (y : EReal) < (((⌈y⌉₊ + 1 : ℕ) : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    push_cast
    linarith [Nat.le_ceil y]
  refine lt_of_lt_of_le hlt (le_limsup_of_frequently_le' ?_)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hM⟩ := h (⌈y⌉₊ + 1) N
  refine ⟨n, hn, ?_⟩
  rw [EReal.coe_le_coe_iff, f_eq]
  have h1 := (Rat.cast_le (K := ℝ)).mpr hM
  push_cast at h1 ⊢
  exact h1
