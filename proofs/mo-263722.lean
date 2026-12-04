import OMAStatements.S_mo_263722
import Mathlib.Algebra.Ring.Pi

open Set

namespace OMA.MO263722

private abbrev R := ℕ → ℚ

private def coordinate (n : ℕ) : R := fun k => if k = n then 1 else 0

private def point (n : ℕ) : PrimeSpectrum R :=
  ⟨RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ℚ) n), RingHom.ker_isPrime _⟩

private theorem point_mem (n m : ℕ) :
    point n ∈ PrimeSpectrum.basicOpen (coordinate m) ↔ n = m := by
  rw [PrimeSpectrum.mem_basicOpen]
  change ¬ (if n = m then (1 : ℚ) else 0) = 0 ↔ n = m
  split <;> simp_all

private theorem coordinate_sq (n : ℕ) : coordinate n * coordinate n = coordinate n := by
  ext k
  change (if k = n then (1 : ℚ) else 0) * (if k = n then 1 else 0) =
    (if k = n then 1 else 0)
  split <;> simp

private theorem map_eq_zero_of_mem (p : PrimeSpectrum R) (n : ℕ)
    (hn : coordinate n ∈ p.asIdeal) :
    algebraMap R (Localization.AtPrime p.asIdeal) (coordinate n) = 0 := by
  let f := algebraMap R (Localization.AtPrime p.asIdeal)
  have hc : 1 - coordinate n ∉ p.asIdeal := by
    intro h
    have h1 : (1 : R) ∈ p.asIdeal := by
      simpa using p.asIdeal.add_mem h hn
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hu : IsUnit (f (1 - coordinate n)) :=
    IsLocalization.map_units _ (⟨1 - coordinate n, hc⟩ : p.asIdeal.primeCompl)
  have hm : (1 - coordinate n) * coordinate n = 0 := by
    rw [sub_mul, one_mul, coordinate_sq, sub_self]
  exact (IsUnit.mul_right_eq_zero hu).mp (by rw [← map_mul, hm, map_zero])

end OMA.MO263722

open OMA.MO263722

theorem OMA.solution : type_of% @OMA.S_mo_263722.main := by
  classical
  let U : TopologicalSpace.Opens (PrimeSpectrum R) :=
    ⟨⋃ n, (PrimeSpectrum.basicOpen (coordinate n) : Set (PrimeSpectrum R)),
      isOpen_iUnion fun n => (PrimeSpectrum.basicOpen (coordinate n)).2⟩
  refine ⟨U, Ideal.span (Set.range coordinate), ?_, ?_⟩
  · intro hU
    have hComp : IsCompact (U : Set (PrimeSpectrum R)) := hU.1.isCompact
    obtain ⟨s, hs⟩ := hComp.elim_finite_subcover
      (fun n => (PrimeSpectrum.basicOpen (coordinate n) : Set (PrimeSpectrum R)))
      (fun n => (PrimeSpectrum.basicOpen (coordinate n)).2) Set.Subset.rfl
    let n := s.sup id + 1
    have hn : n ∉ s := by
      intro h
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) h
      dsimp [n] at hle
      omega
    have hp : point n ∈ (U : Set (PrimeSpectrum R)) :=
      Set.mem_iUnion.mpr ⟨n, (point_mem n n).mpr rfl⟩
    obtain ⟨m, hm, hpm⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact hn ((point_mem n m).mp hpm ▸ hm)
  · intro p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      have hnp := (PrimeSpectrum.mem_basicOpen (coordinate n) p).mp hn
      let f := algebraMap R (Localization.AtPrime p.asIdeal)
      have hu : IsUnit (f (coordinate n)) := IsLocalization.map_units _ (⟨coordinate n, hnp⟩ : p.asIdeal.primeCompl)
      apply Ideal.eq_top_of_isUnit_mem _ _ hu
      exact Ideal.mem_map_of_mem f (Ideal.subset_span ⟨n, rfl⟩)
    · intro hp
      let f := algebraMap R (Localization.AtPrime p.asIdeal)
      apply le_antisymm _ bot_le
      rw [Ideal.map_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have hn : coordinate n ∈ p.asIdeal := by
        by_contra hn
        exact hp (Set.mem_iUnion.mpr ⟨n, (PrimeSpectrum.mem_basicOpen (coordinate n) p).mpr hn⟩)
      change f (coordinate n) ∈ (⊥ : Ideal (Localization.AtPrime p.asIdeal))
      simpa only [Ideal.mem_bot] using map_eq_zero_of_mem p n hn
