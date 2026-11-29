/- Eqs. (S17) and (S18) of the supplement: the integral of the period. -/
import HannayLean.Defs

open Real Set Filter Topology Polynomial MeasureTheory
open scoped NNReal ENNReal

namespace HannayLean.AuxE1


/-- coefficients of the termwise primitive of a power series -/
noncomputable def bseq (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | (m + 1) => c m / (m + 1)

theorem localPrim {A : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {x0 : ℝ} {ρ : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall A p x0 ρ) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x0 ∧ ∀ y ∈ Metric.eball x0 ρ, HasDerivAt G (A y) y := by
  set q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (bseq p.coeff)
    with hqdef
  have hq : ρ ≤ q.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    obtain ⟨C, hC, hb⟩ := p.norm_mul_pow_le_of_lt_radius (hr.trans_le h.r_le)
    apply q.le_radius_of_bound (r * C)
    intro n
    rw [hqdef, FormalMultilinearSeries.ofScalars_norm]
    cases n with
    | zero => simp [bseq]; positivity
    | succ m =>
      have := hb m
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef] at this
      simp only [bseq, norm_div, pow_succ]
      have hm : (1:ℝ) ≤ ‖((m:ℝ) + 1)‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
      have h0 : 0 ≤ ‖p.coeff m‖ * (r:ℝ) ^ m := by positivity
      calc ‖p.coeff m‖ / ‖((m:ℝ) + 1)‖ * ((r:ℝ) ^ m * r)
          ≤ ‖p.coeff m‖ * ((r:ℝ) ^ m * r) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_self (norm_nonneg _) hm
        _ = (‖p.coeff m‖ * (r:ℝ) ^ m) * r := by ring
        _ ≤ C * r := mul_le_mul_of_nonneg_right this (by positivity)
        _ = r * C := by ring
  have hpos : 0 < q.radius := lt_of_lt_of_le h.r_pos hq
  have hS := (q.hasFPowerSeriesOnBall hpos).comp_sub x0
  rw [zero_add] at hS
  set G : ℝ → ℝ := fun z => q.sum (z - x0) with hG
  refine ⟨G, hS.analyticAt, fun y hy => ?_⟩
  have hyq : y ∈ Metric.eball x0 q.radius := Metric.eball_subset_eball hq hy
  have hdiff : DifferentiableAt ℝ G y := (hS.analyticAt_of_mem hyq).differentiableAt
  have hDS := hS.fderiv
  have hz : y - x0 ∈ Metric.eball (0:ℝ) q.radius := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    rw [Metric.mem_eball, edist_dist, Real.dist_eq] at hyq; exact hyq
  have hsum1 := (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).hasSum (hDS.hasSum hz)
  have hzA : y - x0 ∈ Metric.eball (0:ℝ) ρ := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    rw [Metric.mem_eball, edist_dist, Real.dist_eq] at hy; exact hy
  have hsum2 := h.hasSum hzA
  have heq : (fun n => (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))
      (q.derivSeries n (fun _ => y - x0))) = fun n => p n (fun _ => y - x0) := by
    funext n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
      FormalMultilinearSeries.derivSeries_coeff_one, hqdef,
      FormalMultilinearSeries.coeff_ofScalars, bseq, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
  rw [heq, add_sub_cancel] at hsum1
  rw [add_sub_cancel] at hsum2
  have : deriv G y = A y := by
    rw [← fderiv_apply_one_eq_deriv]; exact hsum1.unique hsum2
  rw [← this]; exact hdiff.hasDerivAt

theorem analyticOn_of_hasDerivAt {I : Set ℝ} (hI : IsOpen I) {A F : ℝ → ℝ}
    (hA : AnalyticOnNhd ℝ A I) (hF : ∀ x ∈ I, HasDerivAt F (A x) x) : AnalyticOnNhd ℝ F I := by
  intro x0 hx0
  obtain ⟨p, ρ, hp⟩ := hA x0 hx0
  obtain ⟨G, hGa, hGd⟩ := localPrim hp
  have hU : IsOpen (I ∩ Metric.eball x0 ρ) := hI.inter Metric.isOpen_eball
  have hx0U : x0 ∈ I ∩ Metric.eball x0 ρ := ⟨hx0, Metric.mem_eball_self hp.r_pos⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x0 hx0U
  have hconst : ∀ y ∈ Metric.ball x0 ε, (F - G) y = (F - G) x0 := by
    intro y hy
    have hd : ∀ z ∈ Metric.ball x0 ε, HasDerivAt (F - G) 0 z := by
      intro z hz
      have := (hF z (hball hz).1).sub (hGd z (hball hz).2)
      simpa using this
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x0 ε).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy (Metric.mem_ball_self hε)
  have hev : (fun y => G y + (F x0 - G x0)) =ᶠ[𝓝 x0] F := by
    filter_upwards [Metric.ball_mem_nhds x0 hε] with y hy
    have := hconst y hy
    simp only [Pi.sub_apply] at this
    linarith
  exact (hGa.add analyticAt_const).congr hev

theorem analyticOnNhd_dslope {I : Set ℝ} (h0 : (0:ℝ) ∈ I) {F : ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F I) : AnalyticOnNhd ℝ (dslope F 0) I := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨p, hp⟩ := hF 0 h0
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have hev : (fun y => y⁻¹ * (F y - F 0)) =ᶠ[𝓝 x] dslope F 0 := by
      filter_upwards [eventually_ne_nhds hx0] with y hy
      rw [dslope_of_ne _ hy, slope_def_field, sub_zero, inv_mul_eq_div]
    refine AnalyticAt.congr ?_ hev
    exact (analyticAt_id.inv hx0).mul ((hF x hx).sub analyticAt_const)

theorem exists_sol {r : ℝ} (hr : 0 < r) {C : ℝ → ℝ} (hC : AnalyticOnNhd ℝ C (Ioo (-r) r)) :
    ∃ γ : ℝ → ℝ, AnalyticOnNhd ℝ γ (Ioo (-r) r) ∧ γ 0 = C 0 ∧
      ∀ s ∈ Ioo (-r) r, γ s + s * deriv γ s = C s := by
  have h0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hcont : ContinuousOn C (Ioo (-r) r) := hC.continuousOn
  set F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, C t with hFdef
  have hFd : ∀ x ∈ Ioo (-r) r, HasDerivAt F (C x) x := by
    intro x hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (ordConnected_Ioo.uIcc_subset h0 hx)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hFa : AnalyticOnNhd ℝ F (Ioo (-r) r) := analyticOn_of_hasDerivAt isOpen_Ioo hC hFd
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hγa : AnalyticOnNhd ℝ (dslope F 0) (Ioo (-r) r) := analyticOnNhd_dslope h0 hFa
  have hkey : (fun s => s * dslope F 0 s) = F := by
    funext s
    have := sub_smul_dslope F 0 s
    simpa [hF0] using this
  refine ⟨dslope F 0, hγa, ?_, fun s hs => ?_⟩
  · rw [dslope_same]; exact (hFd 0 h0).deriv
  · have h1 : HasDerivAt (fun s => s * dslope F 0 s) (1 * dslope F 0 s + s * deriv (dslope F 0) s) s :=
      (hasDerivAt_id s).mul (hγa s hs).differentiableAt.hasDerivAt
    rw [hkey] at h1
    have := h1.unique (hFd s hs)
    linarith

end HannayLean.AuxE1

namespace HannayLean

open HannayLean.AuxE1

/-- Eq. (S17) of the supplement. -/
theorem integral_pow_mul_log_inv (n : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ∫ t in (0 : ℝ)..s, t ^ n * Real.log (1 / t)
      = s ^ (n + 1) / (n + 1) * (Real.log (1 / s) + 1 / (n + 1)) := by
  have hn : (0:ℝ) < n + 1 := by positivity
  set G : ℝ → ℝ := fun t => -(t ^ n * (t * Real.log t)) / (n + 1) + t ^ (n + 1) / (n + 1) ^ 2
    with hG
  have hGc : Continuous G := by
    rw [hG]; have := Real.continuous_mul_log; fun_prop
  have hder : ∀ t ∈ Ioo (0:ℝ) s, HasDerivAt G (t ^ n * Real.log (1 / t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ n * (t * Real.log t))
        ((n:ℝ) * t ^ (n - 1) * (t * Real.log t) + t ^ n * (1 * Real.log t + t * t⁻¹)) t :=
      (hasDerivAt_pow n t).mul ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0))
    have h2 : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
      simpa using hasDerivAt_pow (n + 1) t
    have h3 := (h1.neg.div_const ((n:ℝ) + 1)).add (h2.div_const (((n:ℝ) + 1) ^ 2))
    convert h3 using 1
    rw [one_div, Real.log_inv]
    rcases n with _ | m
    · simp; field_simp; ring
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp; ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ n * Real.log (1 / t)) volume 0 s := by
    have : IntervalIntegrable (fun t : ℝ => Real.log (1 / t)) volume 0 s := by
      simp only [one_div, Real.log_inv]
      exact intervalIntegral.intervalIntegrable_log'.neg
    exact this.continuousOn_mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hGc.continuousOn hder hint]
  simp only [hG]
  rw [one_div s, Real.log_inv]
  simp
  field_simp
  ring


theorem exists_alpha_beta (r : ℝ) (hr : 0 < r) (A B : ℝ → ℝ)
    (hA : AnalyticOnNhd ℝ A (Ioo (-r) r)) (hB : AnalyticOnNhd ℝ B (Ioo (-r) r)) :
    ∃ α β : ℝ → ℝ, AnalyticOnNhd ℝ α (Ioo (-r) r) ∧ AnalyticOnNhd ℝ β (Ioo (-r) r) ∧
      β 0 = A 0 ∧ α 0 = A 0 + B 0 ∧
      ∀ s ∈ Ioo (-r) r, β s + s * deriv β s = A s ∧ α s + s * deriv α s - β s = B s := by
  obtain ⟨β, hβa, hβ0, hβ⟩ := exists_sol hr hA
  obtain ⟨α, hαa, hα0, hα⟩ := exists_sol hr (hB.add hβa)
  refine ⟨α, β, hαa, hβa, hβ0, ?_, fun s hs => ⟨hβ s hs, ?_⟩⟩
  · rw [hα0, Pi.add_apply, hβ0]; ring
  · have := hα s hs; simp only [Pi.add_apply] at this; linarith


end HannayLean

