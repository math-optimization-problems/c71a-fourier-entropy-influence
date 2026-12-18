module

public import C71a.FourierBiased
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace C71a


lemma log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
lemma log2_ne : Real.log 2 ≠ 0 := log2_pos.ne'

lemma entTerm_zero' : entTerm 0 = 0 := by simp [entTerm]

lemma entH_nonneg' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ entH p := by
  by_cases hp : p = 0
  · simp [entH, hp]
  · simp only [entH, hp, ↓reduceIte, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp0 hp1) log2_pos.le)

noncomputable def entTermDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else -(2 * t * (Real.log (t ^ 2) + 1) / Real.log 2)

lemma entTerm_even (t : ℝ) : entTerm (-t) = entTerm t := by
  simp [entTerm]

lemma entTerm_mul (a b : ℝ) :
    entTerm (a * b) = a ^ 2 * entTerm b + b ^ 2 * entTerm a := by
  rw [entTerm_eq_entH, entTerm_eq_entH, entTerm_eq_entH, mul_pow,
      entH_mul (sq_nonneg a) (sq_nonneg b)]
  ring

lemma entTermDeriv_neg (t : ℝ) : entTermDeriv (-t) = -entTermDeriv t := by
  by_cases ht : t = 0
  · simp [entTermDeriv, ht]
  · simp only [entTermDeriv, neg_eq_zero, ht, ↓reduceIte, neg_sq]; ring

lemma entTermDeriv_zero : entTermDeriv 0 = 0 := by simp [entTermDeriv]

lemma hasDerivAt_entTerm_ne {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt entTerm (entTermDeriv t) t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hd : HasDerivAt (fun s : ℝ => -((s ^ 2) * (Real.log (s ^ 2) / Real.log 2)))
      (entTermDeriv t) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2)) (2 * t / t ^ 2) t := h1.log ht2
    have h3 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2) / Real.log 2)
        ((2 * t / t ^ 2) / Real.log 2) t := h2.div_const (Real.log 2)
    have h4 := (h1.mul h3).neg
    convert h4 using 1
    simp only [entTermDeriv, ht, ↓reduceIte]
    have hl := log2_ne
    field_simp
  have hev : (fun s : ℝ => -((s ^ 2) * (Real.log (s ^ 2) / Real.log 2))) =ᶠ[nhds t] entTerm := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    simp only [entTerm, hs, ↓reduceIte]
  exact hd.congr_of_eventuallyEq hev.symm

lemma tendsto_mul_log_sq_zero :
    Filter.Tendsto (fun s : ℝ => s * Real.log (s ^ 2)) (nhds 0) (nhds 0) := by
  have h1 : Filter.Tendsto (fun u : ℝ => u * Real.log u) (nhds 0) (nhds 0) := by
    have hc : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
    simpa using hc.tendsto 0
  have ha : Filter.Tendsto (fun s : ℝ => |s| * Real.log |s|) (nhds 0) (nhds 0) :=
    h1.comp (by simpa using continuous_abs.tendsto (0 : ℝ))
  have habs : Filter.Tendsto (fun s : ℝ => (2 : ℝ) * |(|s| * Real.log |s|)|) (nhds 0) (nhds 0) := by
    simpa using ha.abs.const_mul (2 : ℝ)
  have h2 : Filter.Tendsto (fun s : ℝ => (2 : ℝ) * (s * Real.log |s|)) (nhds 0) (nhds 0) := by
    refine squeeze_zero_norm (fun s => ?_) habs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_abs]
  refine h2.congr (fun s => ?_)
  rw [← sq_abs, Real.log_pow]; push_cast; ring

lemma hasDerivAt_entTerm (t : ℝ) : HasDerivAt entTerm (entTermDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [entTermDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Filter.Tendsto (fun s : ℝ => -(s * Real.log (s ^ 2) / Real.log 2)) (nhds 0) (nhds 0) := by
      simpa using (tendsto_mul_log_sq_zero.div_const (Real.log 2)).neg
    have h := h0.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [zero_add, sub_zero, smul_eq_mul, entTerm, hs, ↓reduceIte]
    field_simp
  · exact hasDerivAt_entTerm_ne ht

lemma continuous_entTermDeriv : Continuous entTermDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, entTermDeriv_zero]
    have h : Filter.Tendsto (fun s : ℝ => -(2 * (s * Real.log (s ^ 2) + s) / Real.log 2)) (nhds 0) (nhds 0) := by
      have h1 : Filter.Tendsto (fun s : ℝ => s * Real.log (s ^ 2) + s) (nhds 0) (nhds 0) := by
        simpa using tendsto_mul_log_sq_zero.add continuous_id.continuousAt
      simpa using ((h1.const_mul 2).div_const (Real.log 2)).neg
    refine h.congr (fun s => ?_)
    by_cases hs : s = 0
    · simp [entTermDeriv, hs]
    · simp only [entTermDeriv, hs, ↓reduceIte]; ring
  · have hcont : ContinuousAt (fun s : ℝ => -(2 * s * (Real.log (s ^ 2) + 1) / Real.log 2)) t := by
      fun_prop (disch := positivity)
    exact hcont.congr (by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp only [entTermDeriv, hs, ↓reduceIte])

lemma hasDerivAt_entTermDeriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt entTermDeriv (-(2 * Real.log (t ^ 2) + 6) / Real.log 2) t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hd : HasDerivAt (fun s : ℝ => -(2 * s * (Real.log (s ^ 2) + 1) / Real.log 2))
      (-(2 * Real.log (t ^ 2) + 6) / Real.log 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h3 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2) + 1) (2 * t / t ^ 2) t :=
      (h2.log ht2).add_const 1
    have h4 := ((h1.mul h3).div_const (Real.log 2)).neg
    convert h4 using 1
    have hl := log2_ne
    field_simp; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs
  simp only [entTermDeriv, hs, ↓reduceIte]

lemma taylor_lower_of_monotoneOn {f f' : ℝ → ℝ} {I : Set ℝ} (hconv : Convex ℝ I)
    (hd : ∀ s ∈ I, HasDerivAt f (f' s) s) (hmono : MonotoneOn f' I)
    {r y : ℝ} (hr : r ∈ I) (hy : y ∈ I) :
    f r + (y - r) * f' r ≤ f y := by
  rcases lt_trichotomy r y with hlt | rfl | hgt
  · have hsub : Set.Icc r y ⊆ I := hconv.ordConnected.out hr hy
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hsub (Set.Ioo_subset_Icc_self hs)))
    have hge : f' r ≤ f' ξ := hmono hr (hsub (Set.Ioo_subset_Icc_self hξ)) hξ.1.le
    have hyr : 0 < y - r := sub_pos.mpr hlt
    rw [eq_div_iff hyr.ne'] at hslope
    nlinarith
  · linarith
  · have hsub : Set.Icc y r ⊆ I := hconv.ordConnected.out hy hr
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hsub (Set.Ioo_subset_Icc_self hs)))
    have hle : f' ξ ≤ f' r := hmono (hsub (Set.Ioo_subset_Icc_self hξ)) hr hξ.2.le
    have hry : 0 < r - y := sub_pos.mpr hgt
    rw [eq_div_iff hry.ne'] at hslope
    nlinarith

lemma entTerm_quad_lower {M r x : ℝ} (hM : 0 < M) (hr : |r| ≤ M) (hrx : |r + x| ≤ M) :
    entTerm (r + x) - entTerm r - x * entTermDeriv r ≥
      -(x ^ 2 * (3 / Real.log 2 + 2 * (Real.log M / Real.log 2))) := by
  let K : ℝ := 3 / Real.log 2 + 2 * (Real.log M / Real.log 2)
  let g : ℝ → ℝ := fun s => entTerm s + K * s ^ 2
  let g' : ℝ → ℝ := fun s => entTermDeriv s + 2 * K * s
  have hgd : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h2 : HasDerivAt (fun u : ℝ => K * u ^ 2) (2 * K * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul K using 1; ring
    exact (hasDerivAt_entTerm s).add h2
  have hgc' : Continuous g' := continuous_entTermDeriv.add (continuous_const.mul continuous_id)
  have hg'' : ∀ s : ℝ, s ≠ 0 → |s| ≤ M → HasDerivAt g' ((4 * Real.log M - 2 * Real.log (s ^ 2)) / Real.log 2) s ∧
      0 ≤ (4 * Real.log M - 2 * Real.log (s ^ 2)) / Real.log 2 := by
    intro s hs hle
    constructor
    · have h2 : HasDerivAt (fun u : ℝ => 2 * K * u) (2 * K) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * K)
      convert (hasDerivAt_entTermDeriv hs).add h2 using 1
      simp only [K]; have hl := log2_ne; field_simp; ring
    · apply div_nonneg _ log2_pos.le
      have hsq_le : s ^ 2 ≤ M ^ 2 := by
        have := abs_le.mp hle; nlinarith
      have hs2 : Real.log (s ^ 2) ≤ 2 * Real.log M := by
        calc Real.log (s ^ 2) ≤ Real.log (M ^ 2) := Real.log_le_log (sq_pos_of_ne_zero hs) hsq_le
          _ = 2 * Real.log M := by rw [Real.log_pow]; norm_num
      linarith
  have hmL : MonotoneOn g' (Set.Icc (-M) 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-M) 0) hgc'.continuousOn
    · intro s hs; rw [interior_Icc] at hs
      exact (hg'' s hs.2.ne (abs_le.mpr ⟨hs.1.le, by linarith [hs.2]⟩)).1.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have h := hg'' s hs.2.ne (abs_le.mpr ⟨hs.1.le, by linarith [hs.2]⟩)
      rw [h.1.deriv]; exact h.2
  have hmR : MonotoneOn g' (Set.Icc 0 M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M) hgc'.continuousOn
    · intro s hs; rw [interior_Icc] at hs
      exact (hg'' s hs.1.ne' (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).1.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have h := hg'' s hs.1.ne' (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      rw [h.1.deriv]; exact h.2
  have hm : MonotoneOn g' (Set.Icc (-M) M) := by
    intro a ha b hb hab
    rcases le_or_gt b 0 with hb0 | hb0
    · exact hmL ⟨ha.1, by linarith⟩ ⟨hb.1, hb0⟩ hab
    · rcases le_or_gt 0 a with ha0 | ha0
      · exact hmR ⟨ha0, ha.2⟩ ⟨by linarith, hb.2⟩ hab
      · exact (hmL ⟨ha.1, ha0.le⟩ ⟨by linarith, le_rfl⟩ ha0.le).trans
          (hmR ⟨le_rfl, hM.le⟩ ⟨hb0.le, hb.2⟩ hb0.le)
  have ht := taylor_lower_of_monotoneOn (convex_Icc (-M) M) (fun s _ => hgd s) hm
    (abs_le.mp hr) (abs_le.mp hrx)
  simp only [g, g'] at ht
  linarith

lemma entTerm_sym_lower {M r x : ℝ} (hM : 0 < M) (hr : |r| + |x| ≤ M) :
    entTerm (r + x) + entTerm (r - x) - 2 * entTerm r ≥
      -(2 * x ^ 2 * (3 / Real.log 2 + 2 * (Real.log M / Real.log 2))) := by
  have h1 := entTerm_quad_lower hM (by linarith [abs_nonneg x]) ((abs_add_le r x).trans hr)
  have hrm : |r + -x| ≤ M := by have := abs_add_le r (-x); rw [abs_neg] at this; linarith
  have h2 := entTerm_quad_lower hM (by linarith [abs_nonneg x]) hrm
  rw [← sub_eq_add_neg, neg_sq] at h2
  linarith

lemma entTerm_taylor_pos {lo hi c y : ℝ} (hlo : 0 < lo) (hc : c ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi) :
    (y - c) ^ 2 * (-(3 / Real.log 2 + 2 * (Real.log hi / Real.log 2))) ≤
      entTerm y - entTerm c - (y - c) * entTermDeriv c ∧
    entTerm y - entTerm c - (y - c) * entTermDeriv c ≤
      (y - c) ^ 2 * (-(3 / Real.log 2 + 2 * (Real.log lo / Real.log 2))) := by
  have hhi : 0 < hi := lt_of_lt_of_le hlo (hc.1.trans hc.2)
  have hL := entTerm_quad_lower (M := hi) (r := c) (x := y - c) hhi
    (abs_le.mpr ⟨by linarith [hc.1], hc.2⟩)
    (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [add_sub_cancel] at hL
  refine ⟨by linarith, ?_⟩
  let K : ℝ := 3 / Real.log 2 + 2 * (Real.log lo / Real.log 2)
  let g : ℝ → ℝ := fun s => -entTerm s - K * s ^ 2
  let g' : ℝ → ℝ := fun s => -entTermDeriv s - 2 * K * s
  have hgd : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h2 : HasDerivAt (fun u : ℝ => K * u ^ 2) (2 * K * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul K using 1; ring
    exact (hasDerivAt_entTerm s).neg.sub h2
  have hg'' : ∀ s ∈ Set.Ioo lo hi, HasDerivAt g' ((2 * Real.log (s ^ 2) - 4 * Real.log lo) / Real.log 2) s ∧
      0 ≤ (2 * Real.log (s ^ 2) - 4 * Real.log lo) / Real.log 2 := by
    intro s hs
    have hsp : 0 < s := lt_trans hlo hs.1
    constructor
    · have h2 : HasDerivAt (fun u : ℝ => 2 * K * u) (2 * K) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * K)
      convert (hasDerivAt_entTermDeriv hsp.ne').neg.sub h2 using 1
      simp only [K]; have hl := log2_ne; field_simp; ring
    · apply div_nonneg _ log2_pos.le
      have h1 : 2 * Real.log lo ≤ Real.log (s ^ 2) := by
        calc 2 * Real.log lo = Real.log (lo ^ 2) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.log (s ^ 2) := Real.log_le_log (sq_pos_of_pos hlo) (by nlinarith [hs.1])
      linarith
  have hm : MonotoneOn g' (Set.Icc lo hi) := by
    have hcont : ContinuousOn g' (Set.Icc lo hi) :=
      (continuous_entTermDeriv.neg.sub (continuous_const.mul continuous_id)).continuousOn
    apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi) hcont
    · intro s hs; rw [interior_Icc] at hs
      exact (hg'' s hs).1.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have h := hg'' s hs; rw [h.1.deriv]; exact h.2
  have ht := taylor_lower_of_monotoneOn (convex_Icc lo hi) (fun s _ => hgd s) hm hc hy
  simp only [g, g'] at ht; linarith

lemma entTerm_taylor_same_sign {lo hi c y : ℝ} (hlo : 0 < lo)
    (habs_c : |c| ∈ Set.Icc lo hi) (habs_y : |y| ∈ Set.Icc lo hi) (hsign : 0 ≤ c * y) :
    (y - c) ^ 2 * (-(3 / Real.log 2 + 2 * (Real.log hi / Real.log 2))) ≤
      entTerm y - entTerm c - (y - c) * entTermDeriv c ∧
    entTerm y - entTerm c - (y - c) * entTermDeriv c ≤
      (y - c) ^ 2 * (-(3 / Real.log 2 + 2 * (Real.log lo / Real.log 2))) := by
  have hc0 : c ≠ 0 := by intro h; rw [h, abs_zero] at habs_c; linarith [habs_c.1]
  rcases lt_or_gt_of_ne hc0 with hcn | hcp
  · have hyn : y ≤ 0 := by nlinarith
    have h := entTerm_taylor_pos hlo (by rwa [abs_of_neg hcn] at habs_c) (by rwa [abs_of_nonpos hyn] at habs_y)
    rw [entTerm_even, entTerm_even, entTermDeriv_neg] at h
    convert h using 2 <;> ring
  · have hyp : 0 ≤ y := by nlinarith
    exact entTerm_taylor_pos hlo (by rwa [abs_of_pos hcp] at habs_c) (by rwa [abs_of_nonneg hyp] at habs_y)

lemma log_taylor_pos {lo hi c y : ℝ} (hlo : 0 < lo) (hc : c ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi) :
    -((y - c) ^ 2 / (2 * lo ^ 2)) ≤ Real.log y - Real.log c - (y - c) / c ∧
    Real.log y - Real.log c - (y - c) / c ≤ -((y - c) ^ 2 / (2 * hi ^ 2)) := by
  have hsp : ∀ s ∈ Set.Icc lo hi, 0 < s := fun s hs => lt_of_lt_of_le hlo hs.1
  have hlo2 : 0 < lo ^ 2 := sq_pos_of_pos hlo
  have hhi2 : 0 < hi ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hlo (hc.1.trans hc.2))
  constructor
  · let g : ℝ → ℝ := fun s => Real.log s + s ^ 2 / (2 * lo ^ 2)
    let g' : ℝ → ℝ := fun s => s⁻¹ + s / lo ^ 2
    have hgd : ∀ s ∈ Set.Icc lo hi, HasDerivAt g (g' s) s := by
      intro s hs
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / (2 * lo ^ 2)) (s / lo ^ 2) s := by
        convert (hasDerivAt_pow 2 s).div_const (2 * lo ^ 2) using 1; ring
      exact (Real.hasDerivAt_log (hsp s hs).ne').add h2
    have hm : MonotoneOn g' (Set.Icc lo hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
      · exact (continuousOn_id.inv₀ (fun s hs => (hsp s hs).ne')).add
          (continuous_id.div_const (lo ^ 2)).continuousOn
      · intro s hs; rw [interior_Icc] at hs
        have hp := lt_trans hlo hs.1
        exact ((hasDerivAt_inv hp.ne').add ((hasDerivAt_id s).div_const (lo ^ 2))).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hp := lt_trans hlo hs.1
        have hd : HasDerivAt g' (-(s ^ 2)⁻¹ + 1 / lo ^ 2) s := by
          simpa [g', Pi.add_def] using (hasDerivAt_inv hp.ne').add ((hasDerivAt_id s).div_const (lo ^ 2))
        rw [hd.deriv]
        have hs2 : lo ^ 2 ≤ s ^ 2 := by nlinarith [hs.1]
        have := inv_anti₀ hlo2 hs2
        rw [one_div]; linarith
    have ht := taylor_lower_of_monotoneOn (convex_Icc lo hi) hgd hm hc hy
    simp only [g, g'] at ht
    have hne := (hsp c hc).ne'
    have hne_lo := hlo2.ne'
    have hsub : Real.log c + c ^ 2 / (2 * lo ^ 2) + (y - c) * (c⁻¹ + c / lo ^ 2) - y ^ 2 / (2 * lo ^ 2) =
        Real.log c + (y - c) / c - (y - c) ^ 2 / (2 * lo ^ 2) := by
      field_simp; ring
    linarith
  · let g : ℝ → ℝ := fun s => -Real.log s - s ^ 2 / (2 * hi ^ 2)
    let g' : ℝ → ℝ := fun s => -s⁻¹ - s / hi ^ 2
    have hgd : ∀ s ∈ Set.Icc lo hi, HasDerivAt g (g' s) s := by
      intro s hs
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / (2 * hi ^ 2)) (s / hi ^ 2) s := by
        convert (hasDerivAt_pow 2 s).div_const (2 * hi ^ 2) using 1; ring
      exact (Real.hasDerivAt_log (hsp s hs).ne').neg.sub h2
    have hm : MonotoneOn g' (Set.Icc lo hi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
      · exact (continuousOn_id.inv₀ (fun s hs => (hsp s hs).ne')).neg.sub
          (continuous_id.div_const (hi ^ 2)).continuousOn
      · intro s hs; rw [interior_Icc] at hs
        have hp := lt_trans hlo hs.1
        exact ((hasDerivAt_inv hp.ne').neg.sub ((hasDerivAt_id s).div_const (hi ^ 2))).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hp := lt_trans hlo hs.1
        have hd : HasDerivAt g' (- -(s ^ 2)⁻¹ - 1 / hi ^ 2) s := by
          simpa [g', Pi.sub_def] using (hasDerivAt_inv hp.ne').neg.sub ((hasDerivAt_id s).div_const (hi ^ 2))
        rw [hd.deriv]
        have hs2 : s ^ 2 ≤ hi ^ 2 := by nlinarith [hs.2]
        have := inv_anti₀ (sq_pos_of_pos hp) hs2
        rw [one_div]; linarith
    have ht := taylor_lower_of_monotoneOn (convex_Icc lo hi) hgd hm hc hy
    simp only [g, g'] at ht
    have hne := (hsp c hc).ne'
    have hne_hi := hhi2.ne'
    have hsub : -Real.log c - c ^ 2 / (2 * hi ^ 2) + (y - c) * (-c⁻¹ - c / hi ^ 2) + y ^ 2 / (2 * hi ^ 2) =
        -(Real.log c + (y - c) / c - (y - c) ^ 2 / (2 * hi ^ 2)) := by
      field_simp; ring
    linarith

lemma entTerm_mono_on_half : MonotoneOn entTerm (Set.Icc 0 (1 / 2 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (fun s _ => (hasDerivAt_entTerm s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_entTerm s).differentiableAt.differentiableWithinAt)
  intro s hs; rw [interior_Icc] at hs
  rw [(hasDerivAt_entTerm s).deriv]
  simp only [entTermDeriv, hs.1.ne', ↓reduceIte]
  rw [neg_nonneg]
  apply div_nonpos_of_nonpos_of_nonneg _ log2_pos.le
  have he : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h4 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hs2 : s ^ 2 ≤ Real.exp (-1) := by
    have hsp : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hs4 : s ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [hs.1, hs.2]
    have h4e : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he
    rw [Real.exp_neg]; exact hs4.trans h4e
  have hlog : Real.log (s ^ 2) ≤ -1 := by
    calc Real.log (s ^ 2) ≤ Real.log (Real.exp (-1)) := Real.log_le_log (sq_pos_of_pos hs.1) hs2
      _ = -1 := Real.log_exp _
  nlinarith [hs.1]

lemma log_one_add_div_one_sub_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 * s ^ (2 * j + 1)) / (2 * j + 1 : ℝ) ≤
      Real.log ((1 + s) / (1 - s)) ∧
    Real.log ((1 + s) / (1 - s)) ≤
      ∑ j ∈ Finset.range n, (2 * s ^ (2 * j + 1)) / (2 * j + 1 : ℝ) +
        (2 * s ^ (2 * n + 1)) / ((2 * n + 1 : ℝ) * (1 - s ^ 2)) := by
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range n, (2 * u ^ (2 * j + 1)) / (2 * j + 1 : ℝ)
  let R : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - S u
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt R ((2 * u ^ (2 * n)) / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
      have heq : (fun t : ℝ => Real.log ((1 + t) / (1 - t))) =ᶠ[nhds u]
          fun t : ℝ => Real.log (1 + t) - Real.log (1 - t) := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (by linarith [hu.2] : u < 1),
          (isOpen_lt continuous_const continuous_id).mem_nhds (by linarith [hu.1] : -1 < u)] with t ht1 ht2
        exact Real.log_div (by change -1 < t at ht2; linarith) (by change t < 1 at ht1; linarith)
      have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id u).const_add 1).log hu2.ne'
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - u)) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log hu1.ne'
      refine (h1.sub h2).congr_of_eventuallyEq heq |>.congr_deriv ?_
      have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    have hS : HasDerivAt S (∑ j ∈ Finset.range n, 2 * u ^ (2 * j)) u := by
      have ht : ∀ j ∈ Finset.range n,
          HasDerivAt (fun t : ℝ => (2 * t ^ (2 * j + 1)) / (2 * j + 1 : ℝ)) (2 * u ^ (2 * j)) u := by
        intro j _
        have hp := (hasDerivAt_pow (2 * j + 1) u).const_mul (2 : ℝ) |>.div_const (2 * j + 1 : ℝ)
        refine hp.congr_deriv ?_
        have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      simpa using HasDerivAt.fun_sum ht
    refine (hlog.sub hS).congr_deriv ?_
    have hgeom : (1 - u ^ 2) * ∑ j ∈ Finset.range n, (u ^ 2) ^ j = 1 - (u ^ 2) ^ n := by
      rw [mul_comm, geom_sum_mul_neg]
    have hsum_eq : ∑ j ∈ Finset.range n, 2 * u ^ (2 * j) = 2 * ∑ j ∈ Finset.range n, (u ^ 2) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_mul]
    rw [hsum_eq]
    have hpow : u ^ (2 * n) = (u ^ 2) ^ n := pow_mul u 2 n
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h1 : 2 - 2 * ((1 - u ^ 2) * ∑ j ∈ Finset.range n, (u ^ 2) ^ j) = 2 * u ^ (2 * n) := by rw [hpow]; linarith
    field_simp; linarith
  have hR0 : R 0 = 0 := by simp [R, S]
  have hcont : ContinuousOn R (Set.Icc 0 s) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ R (Set.Ioo 0 s) :=
    fun u hu => (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  constructor
  · have hm : MonotoneOn R (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont (by rw [interior_Icc]; exact hdiff)
      intro u hu; rw [interior_Icc] at hu
      rw [(hderiv u (Set.Ioo_subset_Icc_self hu)).deriv]
      apply div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu.1.le _)) (by nlinarith [hu.1, hu.2])
    have := hm ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    rw [hR0] at this; simp only [R] at this; linarith
  · let U : ℝ → ℝ := fun u => (2 * u ^ (2 * n + 1)) / ((2 * n + 1 : ℝ) * (1 - s ^ 2)) - R u
    have hUs : 0 < 1 - s ^ 2 := by nlinarith
    have hm : MonotoneOn U (Set.Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      · exact ((continuous_const.mul (continuous_pow _)).div_const _).continuousOn.sub hcont
      · intro u hu; rw [interior_Icc] at hu
        exact ((((hasDerivAt_pow (2 * n + 1) u).const_mul 2).div_const _).sub
          (hderiv u (Set.Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        have h1 : HasDerivAt (fun t : ℝ => (2 * t ^ (2 * n + 1)) / ((2 * n + 1 : ℝ) * (1 - s ^ 2)))
            ((2 * u ^ (2 * n)) / (1 - s ^ 2)) u := by
          refine (((hasDerivAt_pow (2 * n + 1) u).const_mul 2).div_const _).congr_deriv ?_
          have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
          have hne2 : 1 - s ^ 2 ≠ 0 := hUs.ne'
          push_cast; field_simp
        have hdU : HasDerivAt U ((2 * u ^ (2 * n)) / (1 - s ^ 2) - (2 * u ^ (2 * n)) / (1 - u ^ 2)) u :=
          h1.sub (hderiv u (Set.Ioo_subset_Icc_self hu))
        rw [hdU.deriv, sub_nonneg]
        apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hu.1.le _)) hUs (by nlinarith [hu.1, hu.2])
    have := hm ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    have hU0 : U 0 = 0 := by simp [U, hR0]
    simp only [U, R] at this hU0; linarith

lemma eq4_sum_loss {ι : Type*} [DecidableEq ι] (s : Finset ι) (A D : ι → ℝ) {m x : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hm_lo : (24 : ℝ) / 10000 ≤ m) (hx : |x| ≤ (1 : ℝ) / 1000)
    (hA : ∑ t ∈ s, (A t) ^ 2 ≤ 1 - m) (hD : ∑ t ∈ s, (D t) ^ 2 = m - m ^ 2) :
    -(2 * x ^ 2 * (m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)))) ≤
      ∑ t ∈ s, (entTerm (A t + x * D t) + entTerm (A t - x * D t) +
        2 * entTerm (Real.sqrt (1 - x ^ 2) * D t) - 2 * entTerm (A t) - 2 * entTerm (D t)) := by
  classical
  have hx1 : 0 ≤ 1 - x ^ 2 := by have := abs_le.mp hx; nlinarith
  have hsqx : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx1
  let s' := s.filter (fun t => D t ≠ 0)
  have hdrop : ∀ f : ι → ℝ, (∀ t ∈ s, D t = 0 → f t = 0) → ∑ t ∈ s, f t = ∑ t ∈ s', f t := by
    intro f hf; symm; apply Finset.sum_subset (Finset.filter_subset _ s)
    intro t ht hns
    exact hf t ht (Classical.byContradiction fun hne => hns (Finset.mem_filter.mpr ⟨ht, hne⟩))
  rw [hdrop _ (fun t _ hd => by simp [hd]; ring)]
  have hW_pos : 0 < m - m ^ 2 := by nlinarith
  have hD' : ∑ t ∈ s', (D t) ^ 2 = m - m ^ 2 := (hdrop _ (fun t _ hd => by simp [hd])).symm.trans hD
  have hA' : ∑ t ∈ s', (A t) ^ 2 ≤ 1 - m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) (fun _ _ _ => sq_nonneg _)).trans hA
  let w : ι → ℝ := fun t => (D t) ^ 2 / (m - m ^ 2)
  let r : ι → ℝ := fun t => |A t / D t| + (1 : ℝ) / 1000
  have hpt : ∀ t ∈ s',
      -(2 * x ^ 2 * ((D t) ^ 2 * (3 / Real.log 2 + 2 * (Real.log (r t) / Real.log 2)))) ≤
        entTerm (A t + x * D t) + entTerm (A t - x * D t) +
        2 * entTerm (Real.sqrt (1 - x ^ 2) * D t) - 2 * entTerm (A t) - 2 * entTerm (D t) := by
    intro t ht
    have hdt : D t ≠ 0 := (Finset.mem_filter.mp ht).2
    have hrt : 0 < r t := by positivity
    have h1 : A t = D t * (A t / D t) := (mul_div_cancel₀ _ hdt).symm
    have h2 : A t + x * D t = D t * (A t / D t + x) := by field_simp
    have h3 : A t - x * D t = D t * (A t / D t - x) := by field_simp
    have h_alg : entTerm (A t + x * D t) + entTerm (A t - x * D t) +
          2 * entTerm (Real.sqrt (1 - x ^ 2) * D t) - 2 * entTerm (A t) - 2 * entTerm (D t) =
        (D t) ^ 2 * (entTerm (A t / D t + x) + entTerm (A t / D t - x) - 2 * entTerm (A t / D t) +
          2 * entTerm (Real.sqrt (1 - x ^ 2))) := by
      have ha1 : entTerm (A t) = (D t) ^ 2 * entTerm (A t / D t) + (A t / D t) ^ 2 * entTerm (D t) := by
        conv_lhs => rw [h1]
        exact entTerm_mul (D t) (A t / D t)
      rw [h2, h3, entTerm_mul, entTerm_mul, entTerm_mul, ha1, hsqx]; ring
    have hsym := entTerm_sym_lower (M := r t) (r := A t / D t) (x := x) hrt (by simp only [r]; linarith)
    have hent_nn : 0 ≤ entTerm (Real.sqrt (1 - x ^ 2)) := by
      rw [entTerm_eq_entH, hsqx]
      exact entH_nonneg' hx1 (by nlinarith)
    rw [h_alg]
    nlinarith [sq_nonneg (D t)]
  have hsum1 := Finset.sum_le_sum hpt
  have hcs : ∑ t ∈ s', (D t) ^ 2 * |A t / D t| ≤ Real.sqrt ((m - m ^ 2) * (1 - m)) := by
    have heq : ∀ t ∈ s', (D t) ^ 2 * |A t / D t| = |D t| * |A t| := by
      intro t ht; have hdt : D t ≠ 0 := (Finset.mem_filter.mp ht).2
      rw [abs_div, ← sq_abs (D t)]; field_simp
    rw [Finset.sum_congr rfl heq]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s' (fun t => |D t|) (fun t => |A t|)
    simp_rw [sq_abs] at hsq
    have hprod : (∑ t ∈ s', D t ^ 2) * (∑ t ∈ s', A t ^ 2) ≤ (m - m ^ 2) * (1 - m) := by
      rw [hD']; exact mul_le_mul_of_nonneg_left hA' hW_pos.le
    exact Real.le_sqrt_of_sq_le (hsq.trans hprod)
  have hjensen : ∑ t ∈ s', (D t) ^ 2 * Real.log (r t) ≤ (m - m ^ 2) * Real.log 21 := by
    have hw_nn : ∀ t ∈ s', 0 ≤ w t := fun t _ => div_nonneg (sq_nonneg _) hW_pos.le
    have hw_sum : ∑ t ∈ s', w t = 1 := by
      simp only [w, ← Finset.sum_div, hD', div_self hW_pos.ne']
    have hr_pos : ∀ t ∈ s', r t ∈ Set.Ioi (0 : ℝ) := fun t _ => by simp only [r, Set.mem_Ioi]; positivity
    have hj : ∑ t ∈ s', w t * Real.log (r t) ≤ Real.log (∑ t ∈ s', w t * r t) := by
      let μ := ∑ t ∈ s', w t * r t
      have hμ : 0 < μ := by
        have h1 : ∑ t ∈ s', w t * ((1 : ℝ) / 1000) ≤ μ :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
            (by simp only [r]; linarith [abs_nonneg (A t / D t)]) (hw_nn t ht)
        rw [← Finset.sum_mul, hw_sum, one_mul] at h1; linarith
      have hpt' : ∀ t ∈ s', w t * Real.log (r t) ≤ w t * (Real.log μ + r t / μ - 1) := by
        intro t ht
        have hrp : 0 < r t := hr_pos t ht
        have hl := Real.log_le_sub_one_of_pos (div_pos hrp hμ)
        rw [Real.log_div hrp.ne' hμ.ne'] at hl
        exact mul_le_mul_of_nonneg_left (by linarith) (hw_nn t ht)
      calc ∑ t ∈ s', w t * Real.log (r t)
          ≤ ∑ t ∈ s', w t * (Real.log μ + r t / μ - 1) := Finset.sum_le_sum hpt'
        _ = (∑ t ∈ s', w t) * (Real.log μ - 1) + (∑ t ∈ s', w t * r t) / μ := by
            rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro t _; ring
        _ = Real.log μ := by rw [hw_sum, one_mul, div_self hμ.ne']; ring
    have hmean : ∑ t ∈ s', w t * r t ≤ 21 := by
      have hexp : ∑ t ∈ s', w t * r t =
          (∑ t ∈ s', (D t) ^ 2 * |A t / D t|) / (m - m ^ 2) + (1 : ℝ) / 1000 := by
        simp only [w, r, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
        congr 1; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro t _; ring
      rw [hexp]
      have hdiv : (∑ t ∈ s', (D t) ^ 2 * |A t / D t|) / (m - m ^ 2) ≤ 20.5 := by
        rw [div_le_iff₀ hW_pos]
        refine hcs.trans (Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩)
        have h1 : 1 ≤ m * (20.5 : ℝ) ^ 2 := by nlinarith
        have h2 : (1 - m) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith [sq_nonneg (m - m ^ 2), show (m - m ^ 2) = m * (1 - m) by ring]
      linarith
    have hmean_pos : 0 < ∑ t ∈ s', w t * r t := by
      have h1 : ∑ t ∈ s', w t * ((1 : ℝ) / 1000) ≤ ∑ t ∈ s', w t * r t :=
        Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (by simp only [r]; linarith [abs_nonneg (A t / D t)]) (hw_nn t ht)
      rw [← Finset.sum_mul, hw_sum, one_mul] at h1; linarith
    have hle : ∑ t ∈ s', w t * Real.log (r t) ≤ Real.log 21 :=
      hj.trans (Real.log_le_log hmean_pos hmean)
    have hwl : ∑ t ∈ s', (D t) ^ 2 * Real.log (r t) = (m - m ^ 2) * ∑ t ∈ s', w t * Real.log (r t) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      simp only [w]; field_simp
    rw [hwl]; exact mul_le_mul_of_nonneg_left hle hW_pos.le
  have hlog21 : 0 ≤ 3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2) := by
    have : (0 : ℝ) ≤ Real.log 21 := Real.log_nonneg (by norm_num)
    positivity
  have hbound : ∑ t ∈ s', (D t) ^ 2 * (3 / Real.log 2 + 2 * (Real.log (r t) / Real.log 2)) ≤
      m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) := by
    have h1 : ∑ t ∈ s', (D t) ^ 2 * (3 / Real.log 2 + 2 * (Real.log (r t) / Real.log 2)) =
        (m - m ^ 2) * (3 / Real.log 2) + 2 * (∑ t ∈ s', (D t) ^ 2 * Real.log (r t)) / Real.log 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hD']
      congr 1; rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [h1]
    have h2 : 2 * (∑ t ∈ s', (D t) ^ 2 * Real.log (r t)) / Real.log 2 ≤
        2 * ((m - m ^ 2) * Real.log 21) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) log2_pos.le
    have h3 : (m - m ^ 2) * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) ≤
        m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hlog21
    have h4 : (m - m ^ 2) * (3 / Real.log 2) + 2 * ((m - m ^ 2) * Real.log 21) / Real.log 2 =
        (m - m ^ 2) * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) := by ring
    linarith
  have hsimp : ∑ t ∈ s', -(2 * x ^ 2 * ((D t) ^ 2 * (3 / Real.log 2 + 2 * (Real.log (r t) / Real.log 2)))) =
      -(2 * x ^ 2 * ∑ t ∈ s', (D t) ^ 2 * (3 / Real.log 2 + 2 * (Real.log (r t) / Real.log 2))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsimp] at hsum1
  nlinarith [sq_nonneg x]

end C71a
