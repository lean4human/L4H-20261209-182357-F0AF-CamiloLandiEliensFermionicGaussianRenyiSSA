import Target

open Filter Set
open scoped Topology

namespace FermionicGaussianRenyi

private theorem endpoint_cases (t : ℝ) (ht : |t| = 1) : t = 1 ∨ t = -1 := by
  by_cases h : 0 ≤ t
  · left
    simpa only [abs_of_nonneg h] using ht
  · right
    rw [abs_of_neg (lt_of_not_ge h)] at ht
    linarith

private theorem quotient_eq_zero_at_pure_mode (t α : ℝ) (ht : |t| = 1)
    (hα : α ≠ 0) :
    Real.log (((1 + t) / 2) ^ α + ((1 - t) / 2) ^ α) / (1 - α) = 0 := by
  rcases endpoint_cases t ht with rfl | rfl <;>
    norm_num [Real.one_rpow, Real.zero_rpow hα, Real.log_one]

theorem tendsto_renyiQuotient_zero (t : ℝ) (ht : |t| ≤ 1) :
    Tendsto (fun α : ℝ => Real.log (((1 + t) / 2) ^ α + ((1 - t) / 2) ^ α) / (1 - α))
      (𝓝[>] 0) (𝓝 (if |t| < 1 then Real.log 2 else 0)) := by
  by_cases h : |t| < 1
  · rw [ite_eq_left h]
    let p := (1 + t) / 2
    let q := (1 - t) / 2
    have hp : 0 < p := by dsimp [p]; linarith [(abs_lt.mp h).1]
    have hq : 0 < q := by dsimp [q]; linarith [(abs_lt.mp h).2]
    have hP : ContinuousAt (fun α : ℝ => p ^ α) 0 :=
      (Real.continuous_const_rpow hp.ne').continuousAt
    have hQ : ContinuousAt (fun α : ℝ => q ^ α) 0 :=
      (Real.continuous_const_rpow hq.ne').continuousAt
    have hlog := (hP.add hQ).log (by simp : p ^ (0 : ℝ) + q ^ (0 : ℝ) ≠ 0)
    have hden : ContinuousAt (fun α : ℝ => 1 - α) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have hquot : ContinuousAt (fun α : ℝ => Real.log (p ^ α + q ^ α) / (1 - α)) 0 :=
      hlog.div hden (by norm_num)
    have hlim := hquot.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.rpow_zero, one_add_one_eq_two, sub_zero, div_one] using hlim
  · rw [ite_eq_right h]
    have he : |t| = 1 := le_antisymm ht (le_of_not_gt h)
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact (quotient_eq_zero_at_pure_mode t α he (ne_of_gt hα)).symm

theorem tendsto_renyiQuotient_one (t : ℝ) (ht : |t| ≤ 1) :
    let p := (1 + t) / 2
    let q := (1 - t) / 2
    Tendsto (fun α : ℝ => Real.log (p ^ α + q ^ α) / (1 - α)) (𝓝[<] 1)
      (𝓝 (-(p * Real.log p + q * Real.log q))) := by
  dsimp only
  by_cases h : |t| < 1
  · let p := (1 + t) / 2
    let q := (1 - t) / 2
    let F (α : ℝ) := Real.log (p ^ α + q ^ α)
    have hp : 0 < p := by dsimp [p]; linarith [(abs_lt.mp h).1]
    have hq : 0 < q := by dsimp [q]; linarith [(abs_lt.mp h).2]
    have hpq : p + q = 1 := by dsimp [p, q]; ring
    have harg : p ^ (1 : ℝ) + q ^ (1 : ℝ) = 1 := by simpa only [Real.rpow_one] using hpq
    have hF1 : F 1 = 0 := by simp only [F, harg, Real.log_one]
    have hsum := ((hasDerivAt_id (1 : ℝ)).const_rpow hp).add
      ((hasDerivAt_id (1 : ℝ)).const_rpow hq)
    have hF : HasDerivAt F (p * Real.log p + q * Real.log q) 1 := by
      have hd := hsum.log (show p ^ (1 : ℝ) + q ^ (1 : ℝ) ≠ 0 by rw [harg]; norm_num)
      convert hd using 1
      · rfl
      · simp only [Pi.add_apply, id_eq, mul_one, Real.rpow_one, hpq, div_one]
        ring
    have hlim := (hF.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))).neg
    refine hlim.congr' (Eventually.of_forall fun α => ?_)
    change -slope F 1 α = F α / (1 - α)
    rw [slope_def_field, hF1, sub_zero, ← neg_sub α 1, div_neg]
  · have he : |t| = 1 := le_antisymm ht (le_of_not_gt h)
    have htarget : -((1 + t) / 2 * Real.log ((1 + t) / 2) +
        (1 - t) / 2 * Real.log ((1 - t) / 2)) = 0 := by
      rcases endpoint_cases t he with rfl | rfl <;> norm_num [Real.log_one]
    rw [htarget]
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 1) (𝓝 0)).congr' ?_
    filter_upwards [(eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))] with α hα
    exact (quotient_eq_zero_at_pure_mode t α he (ne_of_gt hα)).symm

/-- The frozen mode entropy converges to its rank value from positive orders. -/
theorem tendsto_modeEntropy_zero (t : ℝ) (ht : |t| ≤ 1) :
    Tendsto (fun α => modeEntropy α t) (𝓝[>] 0) (𝓝 (modeEntropy 0 t)) := by
  have hlim := tendsto_renyiQuotient_zero t ht
  simp only [modeEntropy]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with α hpos hlt
  simp only [ite_eq_right (ne_of_gt (show 0 < α from hpos)), ite_eq_right (ne_of_lt hlt)]

/-- The frozen mode entropy converges to its binary von Neumann value from below. -/
theorem tendsto_modeEntropy_one (t : ℝ) (ht : |t| ≤ 1) :
    Tendsto (fun α => modeEntropy α t) (𝓝[<] 1) (𝓝 (modeEntropy 1 t)) := by
  have hlim := tendsto_renyiQuotient_one t ht
  simp only [modeEntropy, ite_eq_right one_ne_zero]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))] with α hlt hpos
  simp only [ite_eq_right (ne_of_gt hpos), ite_eq_right (ne_of_lt (show α < 1 from hlt))]

end FermionicGaussianRenyi
