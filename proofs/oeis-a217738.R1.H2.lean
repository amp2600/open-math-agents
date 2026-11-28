import OMAReductions.R_oeis_a217738_R1

/-!
# oeis-a217738.R1.H2: every term is a multiple of 12

Suppose `0 < k` and `k * (k + 1)` divides `fib k`.

* `k * (k + 1)` is even, so `2 = fib 3` divides `fib k`.
* By `fib (gcd m n) = gcd (fib m) (fib n)`, if `fib m` divides `fib k` then
  `fib (gcd m k) = fib m`. For `m = 3` and `m = 4` no proper divisor `d` of `m`
  has `fib d = fib m` (the values `fib 0, fib 1, fib 2` are `0, 1, 1`, while
  `fib 3 = 2` and `fib 4 = 3`), so `gcd m k = m`, that is `m` divides `k`.
* Hence `3` divides `k`, so `3 = fib 4` divides `k * (k + 1)` and therefore
  `fib k`, which gives `4` divides `k`. Together `12` divides `k`.
-/

namespace OMAProof.A217738H2

/-- If no proper divisor of `m` has the same Fibonacci number as `m`, then
`fib m ∣ fib k` forces `m ∣ k`. -/
theorem dvd_of_fib_dvd (m k : ℕ) (hm : ∀ d, d ∣ m → d ≠ m → Nat.fib d ≠ Nat.fib m)
    (h : Nat.fib m ∣ Nat.fib k) : m ∣ k := by
  have h1 : Nat.fib (Nat.gcd m k) = Nat.fib m := by
    rw [Nat.fib_gcd, Nat.gcd_eq_left h]
  by_contra hne
  exact hm _ (Nat.gcd_dvd_left m k) (fun e => hne (e ▸ Nat.gcd_dvd_right m k)) h1

theorem three_ok : ∀ d, d ∣ 3 → d ≠ 3 → Nat.fib d ≠ Nat.fib 3 := by
  intro d hd hne
  have hle : d ≤ 3 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d <;> revert hd hne <;> decide

theorem four_ok : ∀ d, d ∣ 4 → d ≠ 4 → Nat.fib d ≠ Nat.fib 4 := by
  intro d hd hne
  have hle : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d <;> revert hd hne <;> decide

end OMAProof.A217738H2

open OMAProof.A217738H2 in
theorem OMA.solution : OMA.R_oeis_a217738_R1.H2 := by
  intro k hk
  unfold OMA.S_oeis_a217738.IsTerm at hk
  obtain ⟨_, hdvd⟩ := hk
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib4 : Nat.fib 4 = 3 := by decide
  have h2 : Nat.fib 3 ∣ Nat.fib k := by
    rw [hfib3]
    exact (Nat.even_mul_succ_self k).two_dvd.trans hdvd
  have h3k : 3 ∣ k := dvd_of_fib_dvd 3 k three_ok h2
  have h3 : Nat.fib 4 ∣ Nat.fib k := by
    rw [hfib4]
    exact (h3k.mul_right (k + 1)).trans hdvd
  have h4k : 4 ∣ k := dvd_of_fib_dvd 4 k four_ok h3
  omega
