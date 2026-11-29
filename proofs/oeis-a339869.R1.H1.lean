import OMAReductions.R_oeis_a339869_R1

/-!
# oeis-a339869.R1.H1: non-squarefree n never satisfy k * phi(n) = n - 1

If `n` is not squarefree, pick a prime `p` with `p * p ∣ n`. Then
`phi(p * p) = p * (p - 1)` divides `phi(n)`, so `p ∣ phi(n)` and hence `p ∣ k * phi(n) = n - 1`.
Also `p ∣ n`, so `p` divides `n - (n - 1) = 1`, which is impossible for a prime.
-/

namespace OMAProof.A339869H1

lemma prime_dvd_totient {n p : ℕ} (hp : p.Prime) (h : p * p ∣ n) : p ∣ Nat.totient n := by
  have h1 : Nat.totient (p * p) = p * (p - 1) := by
    rw [← pow_two, Nat.totient_prime_pow hp (by norm_num)]
    ring
  exact (Dvd.intro _ h1.symm).trans (Nat.totient_dvd_of_dvd h)

end OMAProof.A339869H1

theorem OMA.solution : OMA.R_oeis_a339869_R1.H1 := by
  intro n k hn hsq heq
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  have h1 : p ∣ n - 1 := heq ▸ dvd_mul_of_dvd_right (OMAProof.A339869H1.prime_dvd_totient hp hpp) k
  have h2 : p ∣ n := (Dvd.intro p rfl).trans hpp
  have h3 : p ∣ n - (n - 1) := Nat.dvd_sub h2 h1
  rw [Nat.sub_sub_self hn.le] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
