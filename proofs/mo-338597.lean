import OMAStatements.S_mo_338597
import Mathlib.Algebra.Module.Torsion.Prod

open OMA.S_mo_338597

namespace OMA.MO338597

private theorem mem_fibre {b : B} (hb : b.1 ∈ m) : b ∈ mB := by
  have ha : (algebraMap A B b.1) ∈ mB := Ideal.mem_map_of_mem _ hb
  have hf : ((1, 0) : B) * algebraMap A B b.1 ∈ mB :=
    mB.mul_mem_left _ ha
  have hfirst : ((b.1, 0) : B) ∈ mB := by simpa using hf
  have ht : t ∈ m := by
    change (PowerSeries.X : PowerSeries ℚ) ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ)
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (by simp)
  have ht' : algebraMap A B t ∈ mB := Ideal.mem_map_of_mem _ ht
  obtain ⟨u, hu⟩ := (IsLocalization.map_units L (⟨t, 1, pow_one _⟩ :
    Submonoid.powers t) : IsUnit (algebraMap A L t))
  have he : ((0, 1) : B) ∈ mB := by
    have h := mB.mul_mem_left ((0, ↑u⁻¹) : B) ht'
    convert h using 1
    apply Prod.ext
    · simp
    · change (1 : L) = (↑u⁻¹ : L) * algebraMap A L t
      rw [← hu]
      simp
  have hsecond : ((0, b.2) : B) ∈ mB := by
    simpa using mB.mul_mem_left ((0, b.2) : B) he
  simpa using mB.add_mem hfirst hsecond

private theorem special_bijective : Function.Bijective specialMap := by
  constructor
  · apply (injective_iff_map_eq_zero specialMap).mpr
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk m (project b) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_fibre (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk mB (a, 0), rfl⟩

private theorem image_not_dense : ¬ Dense (Set.range (PrimeSpectrum.comap project.toRingHom)) := by
  let _ : IsDomain L := Localization.Away.isDomain PowerSeries.X_ne_zero
  let bad : PrimeSpectrum B := PrimeSpectrum.comap (RingHom.snd A L) ⟨⊥, Ideal.isPrime_bot⟩
  let e : B := (0, 1)
  have hsub : Set.range (PrimeSpectrum.comap project.toRingHom) ⊆
      PrimeSpectrum.zeroLocus ({e} : Set B) := by
    rintro _ ⟨p, rfl⟩
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change (0 : A) ∈ p.asIdeal
    exact p.asIdeal.zero_mem
  have hbad : bad ∉ PrimeSpectrum.zeroLocus ({e} : Set B) := by
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change (1 : L) ∉ (⊥ : Ideal L)
    simp
  intro hd
  have hclosure := closure_minimal hsub (PrimeSpectrum.isClosed_zeroLocus _)
  exact hbad (hclosure (by rw [hd.closure_eq]; exact Set.mem_univ bad))

end OMA.MO338597

open OMA.MO338597

theorem OMA.solution : type_of% @OMA.S_mo_338597.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, inferInstance, ?_, special_bijective, image_not_dense⟩
  · infer_instance
  · exact RingHom.Finite.of_surjective _ Prod.fst_surjective
