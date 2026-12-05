import OMAStatements.S_mo_353484
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith

open OMA.S_mo_353484
open Set

private def clip (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clip_mem (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_eq {x : ℝ} (hx : x ∈ Icc 0 1) : clip x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem exists_square_extension :
    ∃ H : ℝ → ℝ × ℝ, Continuous H ∧ MapsTo H univ (Icc 0 1 ×ˢ Icc 0 1) ∧
      SurjOn H cantorSet (Icc 0 1 ×ˢ Icc 0 1) := by
  obtain ⟨g, hg, hgs⟩ := exists_nat_bool_continuous_surjective_of_compact
    (unitInterval × unitInterval)
  let G : C(cantorSet, ℝ × ℝ) :=
    ⟨fun p => (↑(g (cantorSetHomeomorphNatToBool p)).1, ↑(g (cantorSetHomeomorphNatToBool p)).2),
      (continuous_subtype_val.comp (hg.comp cantorSetHomeomorphNatToBool.continuous).fst).prodMk
        (continuous_subtype_val.comp (hg.comp cantorSetHomeomorphNatToBool.continuous).snd)⟩
  obtain ⟨F, hF⟩ := G.exists_restrict_eq isClosed_cantorSet
  let H : ℝ → ℝ × ℝ := fun t => (clip (F t).1, clip (F t).2)
  refine ⟨H, (clip_continuous.comp F.continuous.fst).prodMk
      (clip_continuous.comp F.continuous.snd), ?_, ?_⟩
  · intro t _
    exact ⟨clip_mem _, clip_mem _⟩
  · intro q hq
    obtain ⟨b, hb⟩ := hgs (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
    let t := cantorSetHomeomorphNatToBool.symm b
    have hG : G t = q := by
      change ((↑(g (cantorSetHomeomorphNatToBool t)).1 : ℝ),
          (↑(g (cantorSetHomeomorphNatToBool t)).2 : ℝ)) = q
      rw [show cantorSetHomeomorphNatToBool t = b from
        cantorSetHomeomorphNatToBool.apply_symm_apply b, hb]
    have hFt : F t.1 = q := (congrArg (fun k : C(cantorSet, ℝ × ℝ) => k t) hF).trans hG
    exact ⟨t.1, t.2, by simp [H, hFt, clip_eq hq.1, clip_eq hq.2]⟩

private theorem sphere_continuous_height : Continuous (fun p : Sphere => p.1.2.2 + 1 / 2) :=
  continuous_subtype_val.snd.snd.add continuous_const

private theorem exists_latitude (z : ℝ) (hz₁ : -1 < z) (hz₂ : z < 1) :
    ∃ e : ℝ → Sphere, Function.Injective e ∧ ∀ t, (e t).1.2.2 = z := by
  have hzsq : 0 < 1 - z ^ 2 := by
    have h := mul_pos (show 0 < 1 + z by linarith) (show 0 < 1 - z by linarith)
    nlinarith
  let r := Real.sqrt (1 - z ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 hzsq
  have hrsq : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hzsq.le
  let u : ℝ → ℝ := fun t => Real.arctan t / (Real.pi / 2)
  have hu (t : ℝ) : -1 < u t ∧ u t < 1 := by
    have hπ : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
    exact ⟨(lt_div_iff₀ hπ).2 (by nlinarith [Real.neg_pi_div_two_lt_arctan t]),
      (div_lt_iff₀ hπ).2 (by simpa using Real.arctan_lt_pi_div_two t)⟩
  let e : ℝ → Sphere := fun t => ⟨(r * u t, r * Real.sqrt (1 - u t ^ 2), z), by
    have h := mul_pos (show 0 < 1 + u t by linarith [(hu t).1])
      (show 0 < 1 - u t by linarith [(hu t).2])
    have hs : 0 ≤ 1 - u t ^ 2 := by nlinarith
    change (r * u t) ^ 2 + (r * Real.sqrt (1 - u t ^ 2)) ^ 2 + z ^ 2 = 1
    rw [mul_pow, mul_pow, Real.sq_sqrt hs, hrsq]
    ring⟩
  refine ⟨e, ?_, fun _ => rfl⟩
  intro s t h
  have hx : r * u s = r * u t := congrArg (fun p : Sphere => p.1.1) h
  have he : u s = u t := (mul_right_inj' hr.ne').mp hx
  apply Real.arctan_injective
  exact (div_left_inj' (by positivity : Real.pi / 2 ≠ 0)).mp he

private theorem square_example :
    ∃ f : Sphere → ℝ × ℝ, Continuous f ∧
      range f = Icc 0 1 ×ˢ Icc 0 1 ∧ ∀ q ∈ range f, Uncountable (Fiber f q) := by
  obtain ⟨H, hH, hmap, hsurj⟩ := exists_square_extension
  let f : Sphere → ℝ × ℝ := fun p => H (p.1.2.2 + 1 / 2)
  have hit (q : ℝ × ℝ) (hq : q ∈ Icc 0 1 ×ˢ Icc 0 1) :
      ∃ e : ℝ → Fiber f q, Function.Injective e := by
    obtain ⟨t, ht, hq'⟩ := hsurj hq
    have hinterval := cantorSet_subset_unitInterval ht
    obtain ⟨e, he, hh⟩ := exists_latitude (t - 1 / 2)
      (by linarith [hinterval.1]) (by linarith [hinterval.2])
    refine ⟨fun s => ⟨e s, ?_⟩, ?_⟩
    · change H ((e s).1.2.2 + 1 / 2) = q
      rw [hh, sub_add_cancel]
      exact hq'
    · intro s t h
      exact he (congrArg Subtype.val h)
  have hr : range f = Icc 0 1 ×ˢ Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      exact hmap (mem_univ _)
    · intro q hq
      obtain ⟨e, _⟩ := hit q hq
      exact ⟨(e 0).1, (e 0).2⟩
  refine ⟨f, hH.comp sphere_continuous_height, hr, ?_⟩
  intro q hq
  obtain ⟨e, he⟩ := hit q (hr ▸ hq)
  exact he.uncountable

private theorem fold_continuous : Continuous fold :=
  continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.fst.pow 2)

private def Roots (k : ℝ) := {t : ℝ // t ^ 2 = k}

private noncomputable def fold_fiber_equiv (q : ℝ × ℝ) :
    Fiber fold q ≃ Roots q.2 × Roots (1 - q.1 ^ 2 - q.2) where
  toFun p := by
    have hx : p.1.1.1 = q.1 := congrArg Prod.fst p.2
    have hy : p.1.1.2.1 ^ 2 = q.2 := congrArg Prod.snd p.2
    exact (⟨p.1.1.2.1, hy⟩, ⟨p.1.1.2.2, by linarith [p.1.2, congrArg (· ^ 2) hx]⟩)
  invFun t :=
    ⟨⟨(q.1, t.1.1, t.2.1), by
      change q.1 ^ 2 + t.1.1 ^ 2 + t.2.1 ^ 2 = 1
      linarith [t.1.2, t.2.2]⟩, Prod.ext rfl t.1.2⟩
  left_inv p := by
    have hx : p.1.1.1 = q.1 := congrArg Prod.fst p.2
    exact Subtype.ext (Subtype.ext (Prod.ext hx.symm rfl))
  right_inv _ := rfl

private theorem roots_card (k : ℝ) :
    Nat.card (Roots k) = if k < 0 then 0 else if k = 0 then 1 else 2 := by
  by_cases hn : k < 0
  · have he : IsEmpty (Roots k) := ⟨fun y => by linarith [y.2, sq_nonneg y.1]⟩
    simp [hn]
  · rw [if_neg hn]
    by_cases hz : k = 0
    · subst k
      rw [if_pos rfl, Nat.card_eq_one_iff_exists]
      refine ⟨⟨0, by norm_num⟩, fun y => Subtype.ext ?_⟩
      exact eq_zero_of_pow_eq_zero y.2
    · rw [if_neg hz, Nat.card_eq_two_iff]
      have hk : 0 < k := (le_of_not_gt hn).lt_of_ne (Ne.symm hz)
      have hs := Real.sq_sqrt hk.le
      have hpos := Real.sqrt_pos.2 hk
      let a : Roots k := ⟨Real.sqrt k, hs⟩
      let b : Roots k := ⟨-Real.sqrt k, by simpa using hs⟩
      refine ⟨a, b, ?_, Set.eq_univ_of_forall ?_⟩
      · intro h
        have h' : Real.sqrt k = -Real.sqrt k := congrArg Subtype.val h
        linarith
      · intro y
        have h : (y.1 - Real.sqrt k) * (y.1 + Real.sqrt k) = 0 := by nlinarith [y.2, hs]
        rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (Subtype.ext (sub_eq_zero.mp h))
        · exact Or.inr (Subtype.ext (eq_neg_of_add_eq_zero_left h))

private theorem fold_interior : (interior (range fold)).Nonempty := by
  let U := Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo (1 / 4 : ℝ) (1 / 2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hs : U ⊆ range fold := by
    intro q hq
    have hy : 0 ≤ q.2 := by linarith [hq.2.1]
    have hx2 : q.1 ^ 2 < 1 / 16 := by
      have h := mul_pos (show 0 < q.1 + 1 / 4 by linarith [hq.1.1])
        (show 0 < 1 / 4 - q.1 by linarith [hq.1.2])
      nlinarith
    have hz : 0 ≤ 1 - q.1 ^ 2 - q.2 := by linarith [hq.2.2]
    let p := (fold_fiber_equiv q).symm
      (⟨Real.sqrt q.2, Real.sq_sqrt hy⟩, ⟨Real.sqrt (1 - q.1 ^ 2 - q.2), Real.sq_sqrt hz⟩)
    exact ⟨p.1, p.2⟩
  have hne : U.Nonempty := ⟨(0, 3 / 8), by norm_num [U]⟩
  exact hne.mono (interior_maximal hs hU)

private theorem fold_odd :
    {q | Odd (Nat.card (Fiber fold q))} = {((1 : ℝ), (0 : ℝ)), (-1, 0)} := by
  ext q
  change Odd (Nat.card (Fiber fold q)) ↔ q = (1, 0) ∨ q = (-1, 0)
  rw [Nat.card_congr (fold_fiber_equiv q), Nat.card_prod, roots_card, roots_card]
  constructor
  · intro h
    have hzero : q.2 = 0 ∧ 1 - q.1 ^ 2 - q.2 = 0 := by
      split_ifs at h with h₁ h₂ h₃ h₄ <;> simp_all <;> norm_num [Nat.odd_iff] at h
    have hx : (q.1 - 1) * (q.1 + 1) = 0 := by nlinarith [hzero.1, hzero.2]
    rcases mul_eq_zero.mp hx with hp | hp
    · exact Or.inl (Prod.ext (sub_eq_zero.mp hp) hzero.1)
    · exact Or.inr (Prod.ext (eq_neg_of_add_eq_zero_left hp) hzero.1)
  · rintro (rfl | rfl) <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_353484.main :=
  ⟨square_example, fold_continuous, fold_interior, fold_odd⟩
