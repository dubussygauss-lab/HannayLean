/- Section S5: the top, conditional on DLMF 19.12.1. -/
import HannayLean.Main
import HannayLean.Antideriv

open Real Set Filter Topology Polynomial MeasureTheory

namespace HannayLean

/-- Complete elliptic integral of the first kind, parameter convention. -/
noncomputable def ellK (m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(π / 2), (1 - m * Real.sin θ ^ 2) ^ (-(1 / 2 : ℝ))

/-- DLMF 19.12.1 in the parameter convention, Eq. (S29) of the supplement, taken as a
hypothesis: `K(1-t) = ½ ln(1/t) F(t) + H(t)` with `F, H` analytic on `(-1,1)` and `F(0) = 1`. -/
def DLMF_19_12_1 : Prop :=
  ∃ F H : ℝ → ℝ, AnalyticOnNhd ℝ F (Ioo (-1) 1) ∧ AnalyticOnNhd ℝ H (Ioo (-1) 1) ∧ F 0 = 1 ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ellK (1 - t) = 1 / 2 * Real.log (1 / t) * F t + H t

/-- The elliptic parameter `m(y)` of Eq. (S1). -/
noncomputable def topM (κ y : ℝ) : ℝ := y * (κ - 1) / (κ - y)

/-- `u(y) = dI/dy`, Eq. (S1), for `H = ½(a S_x² + b S_z²)` with `κ = a/b`. -/
noncomputable def topU (κ y : ℝ) : ℝ :=
  (1 - y / κ) ^ (-(1 / 2 : ℝ)) * (2 / π) * ellK (topM κ y) / (2 * Real.sqrt κ)

/-- The action as a function of `y = 2E/b`, Eq. (S2). -/
noncomputable def topI (κ y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, topU κ t

/-- Eq. (S26), first identity, with `y = 1 - (κ-1)μ/(κ-μ)`. -/
theorem mu_identity_m (κ μ : ℝ) (hκ : 1 < κ) (hμ : μ < κ) :
    topM κ (1 - (κ - 1) * μ / (κ - μ)) = 1 - μ := by
  have h1 : κ - μ ≠ 0 := sub_ne_zero.2 (ne_of_gt hμ)
  have h2 : κ - 1 ≠ 0 := sub_ne_zero.2 (ne_of_gt hκ)
  have h3 : κ ≠ 0 := by positivity
  have h4 : κ - (1 - (κ - 1) * μ / (κ - μ)) = κ * (κ - 1) / (κ - μ) := by
    field_simp; ring
  unfold topM
  rw [h4]
  field_simp
  ring

/-- Eq. (S26), second identity. -/
theorem mu_identity_ratio (κ μ : ℝ) (hκ : 1 < κ) (hμ : μ < κ) :
    1 - (1 - (κ - 1) * μ / (κ - μ)) / κ = (κ - 1) / (κ - μ) := by
  have h1 : κ - μ ≠ 0 := sub_ne_zero.2 (ne_of_gt hμ)
  have h3 : κ ≠ 0 := by positivity
  field_simp
  ring

/-- Eq. (S26), third identity. -/
theorem mu_identity_deriv (κ μ : ℝ) (hκ : 1 < κ) (hμ : μ < κ) :
    HasDerivAt (fun μ => 1 - (κ - 1) * μ / (κ - μ)) (-(κ * (κ - 1)) / (κ - μ) ^ 2) μ := by
  have h1 : κ - μ ≠ 0 := sub_ne_zero.2 (ne_of_gt hμ)
  have hd := (((hasDerivAt_id μ).const_mul (κ - 1)).div ((hasDerivAt_id μ).const_sub κ) h1)
  have := (hasDerivAt_const μ (1 : ℝ)).sub hd
  convert this using 1
  simp only [id]
  field_simp
  ring

/-- Section S4 in the form printed in the supplement: `τ = A ln(1/s) + B`,
`δ(s) = ∫₀ˢ τ`, and `f ∘ δ⁻¹` is D-finite on no open subinterval of `δ((0,s1))`. -/
theorem not_dfinite_S2_AB (s0 : ℝ) (hs0 : 0 < s0) (A B f : ℝ → ℝ)
    (hA : AnalyticOnNhd ℝ A (Ioo (-s0) s0)) (hB : AnalyticOnNhd ℝ B (Ioo (-s0) s0))
    (hA0 : 0 < A 0) (hf : AnalyticOnNhd ℝ f (Ioo (-s0) s0))
    (hfnc : ¬ ∀ᶠ s in 𝓝 0, f s = f 0) :
    ∃ s1, 0 < s1 ∧ s1 ≤ s0 ∧
      let τ := fun s => A s * Real.log (1 / s) + B s
      let δ := fun s => ∫ t in (0 : ℝ)..s, τ t
      StrictMonoOn δ (Ioo 0 s1) ∧
      ∀ G : ℝ → ℝ, (∀ s ∈ Ioo 0 s1, G (δ s) = f s) →
        ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ δ '' Ioo 0 s1 →
          ¬ DFiniteOn G J ∧ ¬ DFiniteOnC G J := by
  obtain ⟨α, β, hα, hβ, hβ0, -, hode⟩ := exists_alpha_beta s0 hs0 A B hA hB
  let S : Setting := ⟨s0, hs0, α, β, hα, hβ, by rw [hβ0]; exact hA0⟩
  have hD : ∀ s ∈ Ioo 0 s0, S.D s = A s * Real.log (1 / s) + B s := by
    intro s hs
    have h := hode s ⟨by linarith [hs.1], hs.2⟩
    simp only [Setting.D, Setting.A, Setting.B, Setting.Lam, S]
    rw [h.1, h.2]; ring
  obtain ⟨s1, hs1, hs1', hpos⟩ := exists_s1 S
  refine ⟨s1, hs1, hs1', ?_⟩
  intro τ δ
  have hS0 : S.δ 0 = 0 := by simp [Setting.δ]
  have hδeq : ∀ s ∈ Ioo 0 s1, δ s = S.δ s := by
    intro s hs
    have hss0 : s < s0 := lt_of_lt_of_le hs.2 hs1'
    have hcont : ContinuousOn S.δ (Icc 0 s) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · subst h
        have ht : Tendsto S.δ (𝓝[>] 0) (𝓝 (S.δ 0)) := by rw [hS0]; exact δ_tendsto S
        exact ((continuousWithinAt_Ioi_iff_Ici).1 ht).mono Icc_subset_Ici_self
      · exact (hasDerivAt_δ S x ⟨h, by show x < s0; linarith [hx.2]⟩).continuousAt.continuousWithinAt
    have hder : ∀ x ∈ Ioo 0 s, HasDerivAt S.δ (τ x) x := fun x hx => by
      have hx' : x ∈ Ioo 0 S.s0 := ⟨hx.1, by show x < s0; linarith [hx.2]⟩
      rw [show τ x = S.D x from (hD x hx').symm]
      exact hasDerivAt_δ S x hx'
    have hnn : ∀ x ∈ Ioo 0 s, 0 ≤ τ x := fun x hx => by
      have hx' : x ∈ Ioo 0 s0 := ⟨hx.1, by linarith [hx.2]⟩
      rw [show τ x = S.D x from (hD x hx').symm]
      exact (hpos x ⟨hx.1, lt_trans hx.2 hs.2⟩).le
    have hint : IntervalIntegrable τ volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).2
        (intervalIntegral.integrableOn_deriv_of_nonneg hcont hder hnn)
    show ∫ t in (0 : ℝ)..s, τ t = S.δ s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hcont hder hint, hS0,
      sub_zero]
  have hS2 := not_dfinite_S2 S f hf hfnc s1 hs1 hs1' hpos
  have himg : δ '' Ioo 0 s1 = S.δ '' Ioo 0 s1 := Set.image_congr hδeq
  refine ⟨fun x hx y hy hxy => ?_, ?_⟩
  · rw [hδeq x hx, hδeq y hy]; exact hS2.1 hx hy hxy
  · intro G hG J hJ hJne hJsub
    exact hS2.2 G (fun s hs => by rw [← hδeq s hs]; exact hG s hs) J hJ hJne (himg ▸ hJsub)

namespace AuxE2

lemma base_pos {m s : ℝ} (hm : m < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < 1 - m * s := by
  rcases le_or_gt m 0 with h | h
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h hs0]
  · nlinarith [mul_le_mul_of_nonneg_left hs1 h.le]

lemma ellK_pos {m : ℝ} (hm : m < 1) : 0 < ellK m := by
  have hb : ∀ θ : ℝ, 0 < 1 - m * Real.sin θ ^ 2 := fun θ =>
    base_pos hm (sq_nonneg _) (Real.sin_sq_le_one θ)
  have hc : Continuous fun θ : ℝ => (1 - m * Real.sin θ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Continuous.rpow_const (by fun_prop) (fun θ => Or.inl (hb θ).ne')
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun θ _ => Real.rpow_pos_of_pos (hb θ) _) (by positivity)

lemma ellK_continuousAt {m0 : ℝ} (hm : m0 < 1) : ContinuousAt ellK m0 := by
  set m1 := (m0 + 1) / 2 with hm1
  have hm1' : m1 < 1 := by rw [hm1]; linarith
  have hb : ∀ p : ℝ × ℝ, 0 < 1 - min p.1 m1 * Real.sin p.2 ^ 2 := fun p =>
    base_pos (lt_of_le_of_lt (min_le_right _ _) hm1') (sq_nonneg _) (Real.sin_sq_le_one _)
  have hc : Continuous (Function.uncurry fun (m θ : ℝ) =>
      (1 - min m m1 * Real.sin θ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    show Continuous fun p : ℝ × ℝ => (1 - min p.1 m1 * Real.sin p.2 ^ 2) ^ (-(1 / 2 : ℝ))
    exact Continuous.rpow_const (by fun_prop) (fun p => Or.inl (hb p).ne')
  have hK := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc 0
    (π / 2)).continuousAt (x := m0)
  apply hK.congr
  filter_upwards [Iio_mem_nhds (show m0 < m1 by rw [hm1]; linarith)] with m hm
  simp only [ellK, min_eq_left (le_of_lt (mem_Iio.1 hm))]

lemma topM_lt_one {κ y : ℝ} (hκ : 1 < κ) (hy : y < 1) : topM κ y < 1 := by
  unfold topM
  rw [div_lt_one (by linarith)]
  nlinarith

lemma topU_continuousAt {κ y : ℝ} (hκ : 1 < κ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt (topU κ) y := by
  have hne : κ - y ≠ 0 := by linarith [hy.2]
  have hb : 1 - y / κ ≠ 0 := by
    have : y / κ < 1 := by rw [div_lt_one (by linarith)]; linarith [hy.2]
    linarith
  have hM : ContinuousAt (topM κ) y := by
    unfold topM
    exact (continuousAt_id.mul continuousAt_const).div (continuousAt_const.sub continuousAt_id) hne
  have hE : ContinuousAt (fun z => ellK (topM κ z)) y :=
    ContinuousAt.comp (g := ellK) (ellK_continuousAt (topM_lt_one hκ hy.2)) hM
  unfold topU
  apply ContinuousAt.div_const
  apply ContinuousAt.mul _ hE
  apply ContinuousAt.mul _ continuousAt_const
  exact ContinuousAt.rpow_const (continuousAt_const.sub (continuousAt_id.div_const κ)) (Or.inl hb)

lemma topU_pos {κ y : ℝ} (hκ : 1 < κ) (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < topU κ y := by
  have hb : 0 < 1 - y / κ := by
    have : y / κ < 1 := by rw [div_lt_one (by linarith)]; linarith [hy.2]
    linarith
  have := ellK_pos (topM_lt_one hκ hy.2)
  have := Real.rpow_pos_of_pos hb (-(1 / 2 : ℝ))
  have : 0 < Real.sqrt κ := Real.sqrt_pos.2 (by linarith)
  unfold topU
  positivity

lemma topU_continuousOn {κ : ℝ} (hκ : 1 < κ) : ContinuousOn (topU κ) (Ioo (-1) 1) :=
  fun _ hy => (topU_continuousAt hκ hy).continuousWithinAt

lemma topI_hasDerivAt {κ y : ℝ} (hκ : 1 < κ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (topI κ) (topU κ y) y := by
  have hsub : uIcc 0 y ⊆ Ioo (-1) 1 := by
    intro x hx
    rw [mem_uIcc] at hx
    constructor <;> rcases hx with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
  exact intervalIntegral.integral_hasDerivAt_right
    ((topU_continuousOn hκ).mono hsub).intervalIntegrable
    ((topU_continuousOn hκ).stronglyMeasurableAtFilter isOpen_Ioo y hy)
    (topU_continuousAt hκ hy)

lemma poly_ne_zero_of_comp {p : ℝ[X]} (c : ℝ) (h : p ≠ 0) : p.comp (C c - X) ≠ 0 := by
  intro h0; apply h
  apply Polynomial.funext; intro x
  have := congrArg (Polynomial.eval (c - x)) h0
  simpa using this

lemma polyC_ne_zero_of_comp {p : ℂ[X]} (c : ℂ) (h : p ≠ 0) : p.comp (C c - X) ≠ 0 := by
  intro h0; apply h
  apply Polynomial.funext; intro x
  have := congrArg (Polynomial.eval (c - x)) h0
  simpa using this

lemma dfinite_reflect (E : ℝ → ℝ) (J : Set ℝ) (c : ℝ) (h : DFiniteOn E J) :
    DFiniteOn (fun t => E (c - t)) {t | c - t ∈ J} := by
  obtain ⟨n, p, hpn, hp⟩ := h
  refine ⟨n, fun k => C ((-1 : ℝ) ^ k) * (p k).comp (C c - X),
    mul_ne_zero (by simp) (poly_ne_zero_of_comp c hpn), ?_⟩
  intro t ht
  rw [← hp (c - t) ht]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_comp_const_sub]
  have hsq : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, smul_eq_mul]
  linear_combination ((p k).eval (c - t) * iteratedDeriv k E (c - t)) * hsq

lemma dfiniteC_reflect (E : ℝ → ℝ) (J : Set ℝ) (c : ℝ) (h : DFiniteOnC E J) :
    DFiniteOnC (fun t => E (c - t)) {t | c - t ∈ J} := by
  obtain ⟨n, p, hpn, hp⟩ := h
  refine ⟨n, fun k => C ((-1 : ℂ) ^ k) * (p k).comp (C (c : ℂ) - X),
    mul_ne_zero (by simp) (polyC_ne_zero_of_comp _ hpn), ?_⟩
  intro t ht
  rw [← hp (c - t) ht]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_comp_const_sub]
  have hsq : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, smul_eq_mul]
  push_cast
  linear_combination ((p k).eval ((c : ℂ) - t) * ((iteratedDeriv k E (c - t) : ℝ) : ℂ)) * hsq

noncomputable def yf (κ μ : ℝ) : ℝ := 1 - (κ - 1) * μ / (κ - μ)

noncomputable def muf (κ y : ℝ) : ℝ := κ * (1 - y) / (κ - y)

noncomputable def wf (κ t : ℝ) : ℝ :=
  Real.exp (Real.log ((κ - 1) / (κ - t)) * (-(1 / 2 : ℝ))) * (2 / π) / (2 * Real.sqrt κ) *
    (κ * (κ - 1) / (κ - t) ^ 2)

lemma wf_analytic {κ : ℝ} (hκ : 1 < κ) : AnalyticOnNhd ℝ (wf κ) (Ioo (-1) 1) := by
  intro t ht
  have hne : κ - t ≠ 0 := by linarith [ht.2]
  have hpos : 0 < (κ - 1) / (κ - t) := div_pos (by linarith) (by linarith [ht.2])
  have hden : AnalyticAt ℝ (fun t => κ - t) t := analyticAt_const.sub analyticAt_id
  have hq : AnalyticAt ℝ (fun t => (κ - 1) / (κ - t)) t := analyticAt_const.div hden hne
  have he : AnalyticAt ℝ (fun t => Real.exp (Real.log ((κ - 1) / (κ - t)) * (-(1 / 2 : ℝ)))) t :=
    ((hq.log hpos).mul analyticAt_const).rexp'
  have hr : AnalyticAt ℝ (fun t => κ * (κ - 1) / (κ - t) ^ 2) t :=
    analyticAt_const.div (hden.pow 2) (pow_ne_zero 2 hne)
  exact ((he.mul analyticAt_const).div_const).mul hr

lemma wf_pos {κ t : ℝ} (hκ : 1 < κ) (ht : t < 1) : 0 < wf κ t := by
  have h1 : 0 < κ - 1 := by linarith
  have h2 : 0 < κ - t := by linarith
  have h3 : 0 < Real.sqrt κ := Real.sqrt_pos.2 (by linarith)
  have h4 : 0 < κ := by linarith
  unfold wf
  have := Real.exp_pos (Real.log ((κ - 1) / (κ - t)) * (-(1 / 2 : ℝ)))
  exact mul_pos (div_pos (mul_pos this (by positivity)) (by positivity))
    (div_pos (mul_pos h4 h1) (pow_pos h2 2))

lemma yf_mem {κ μ : ℝ} (hκ : 1 < κ) (hμ : μ ∈ Ioo (0 : ℝ) 1) : yf κ μ ∈ Ioo (0 : ℝ) 1 := by
  have h2 : 0 < κ - μ := by linarith [hμ.2]
  have hlt : (κ - 1) * μ / (κ - μ) < 1 := by
    rw [div_lt_one h2]
    nlinarith [mul_pos (show 0 < κ by linarith) (show 0 < 1 - μ by linarith [hμ.2])]
  have hpos : 0 < (κ - 1) * μ / (κ - μ) := div_pos (mul_pos (by linarith) hμ.1) h2
  unfold yf; constructor <;> linarith

lemma muf_mem {κ y : ℝ} (hκ : 1 < κ) (hy : y ∈ Ioo (0 : ℝ) 1) : muf κ y ∈ Ioo (0 : ℝ) 1 := by
  have h2 : 0 < κ - y := by linarith [hy.2]
  unfold muf; constructor
  · exact div_pos (mul_pos (by linarith) (by linarith [hy.2])) h2
  · rw [div_lt_one h2]; nlinarith [mul_pos hy.1 (show 0 < κ - 1 by linarith)]

lemma yf_muf {κ y : ℝ} (hκ : 1 < κ) (hy : y ∈ Ioo (0 : ℝ) 1) : yf κ (muf κ y) = y := by
  have h2 : κ - y ≠ 0 := by linarith [hy.2]
  have h3 : κ - muf κ y = κ * (κ - 1) / (κ - y) := by unfold muf; field_simp; ring
  have h4 : κ * (κ - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have h5 : κ - 1 ≠ 0 := by linarith
  have h6 : κ ≠ 0 := by linarith
  unfold yf; rw [h3]; unfold muf; field_simp; ring

end AuxE2

/-- Theorem 1 of the main text, conditional on DLMF 19.12.1: the energy `E = (b/2) y` of the
generalized top, as a function of the action, is D-finite on no open interval of actions. -/
theorem theorem1_conditional (hK : DLMF_19_12_1) (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    ∃ Is : ℝ, 0 < Is ∧ StrictMonoOn (topI (a / b)) (Ioo 0 1) ∧
      topI (a / b) '' Ioo 0 1 = Ioo 0 Is ∧
      ∀ E : ℝ → ℝ, (∀ y ∈ Ioo 0 1, E (topI (a / b) y) = b / 2 * y) →
        ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo 0 Is →
          ¬ DFiniteOn E J ∧ ¬ DFiniteOnC E J := by
  obtain ⟨F, H, hF, hH, hF0, hFH⟩ := hK
  have hκ : 1 < a / b := by rw [lt_div_iff₀ hb]; linarith
  set κ := a / b with hκdef
  have hAt : AnalyticOnNhd ℝ (fun t => AuxE2.wf κ t * (F t / 2)) (Ioo (-1) 1) :=
    (AuxE2.wf_analytic hκ).mul hF.div_const
  have hBt : AnalyticOnNhd ℝ (fun t => AuxE2.wf κ t * H t) (Ioo (-1) 1) :=
    (AuxE2.wf_analytic hκ).mul hH
  obtain ⟨α, β, hα, hβ, hβ0, -, hode⟩ := exists_alpha_beta 1 one_pos _ _ hAt hBt
  have hA0 : 0 < AuxE2.wf κ 0 * (F 0 / 2) := by
    rw [hF0]; exact mul_pos (AuxE2.wf_pos hκ (by norm_num)) (by norm_num)
  let S : Setting := ⟨1, one_pos, α, β, hα, hβ, by rw [hβ0]; exact hA0⟩
  have hSD : ∀ μ ∈ Ioo (0 : ℝ) 1, S.D μ = AuxE2.wf κ μ * ellK (1 - μ) := by
    intro μ hμ
    have h := hode μ ⟨by linarith [hμ.1], hμ.2⟩
    simp only [Setting.D, Setting.A, Setting.B, Setting.Lam, S]
    rw [h.1, h.2, hFH μ hμ]; ring
  have hSDpos : ∀ μ ∈ Ioo (0 : ℝ) 1, 0 < S.D μ := by
    intro μ hμ; rw [hSD μ hμ]
    exact mul_pos (AuxE2.wf_pos hκ hμ.2) (AuxE2.ellK_pos (by linarith [hμ.1]))
  set f : ℝ → ℝ := fun μ => b / 2 * AuxE2.yf κ μ with hfdef
  have hf_an : AnalyticOnNhd ℝ f (Ioo (-S.s0) S.s0) := by
    show AnalyticOnNhd ℝ f (Ioo (-1) 1)
    intro t ht
    have hne : κ - t ≠ 0 := by linarith [ht.2]
    have : AnalyticAt ℝ (AuxE2.yf κ) t := by
      unfold AuxE2.yf
      exact analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).div
        (analyticAt_const.sub analyticAt_id) hne)
    exact analyticAt_const.mul this
  have hfnc : ¬ ∀ᶠ s in 𝓝 0, f s = f 0 := by
    intro hev
    obtain ⟨s, hs1, hs2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    have hpos : 0 < (κ - 1) * s / (κ - s) :=
      div_pos (mul_pos (by linarith) hs2.1) (by linarith [hs2.2])
    simp only [f, AuxE2.yf, mul_zero, zero_div, sub_zero] at hs1
    have : 0 < b / 2 * ((κ - 1) * s / (κ - s)) := mul_pos (by positivity) hpos
    nlinarith
  obtain ⟨hSmono, hSmain⟩ := not_dfinite_S2 S f hf_an hfnc 1 one_pos le_rfl hSDpos
  have hderiv0 : ∀ μ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun μ => topI κ (AuxE2.yf κ μ) + S.δ μ) 0 μ := by
    intro μ hμ
    have hμκ : μ < κ := by linarith [hμ.2]
    have hy := AuxE2.yf_mem hκ hμ
    have h1 := (AuxE2.topI_hasDerivAt hκ ⟨by linarith [hy.1], hy.2⟩).comp μ
      (mu_identity_deriv κ μ hκ hμκ : HasDerivAt (AuxE2.yf κ) _ μ)
    have h2 := hasDerivAt_δ S μ hμ
    refine (h1.add h2).congr_deriv ?_
    rw [hSD μ hμ]
    have hm : topM κ (AuxE2.yf κ μ) = 1 - μ := mu_identity_m κ μ hκ hμκ
    have hr : 1 - AuxE2.yf κ μ / κ = (κ - 1) / (κ - μ) := mu_identity_ratio κ μ hκ hμκ
    have hq : 0 < (κ - 1) / (κ - μ) := div_pos (by linarith) (by linarith)
    unfold topU
    rw [hm, hr, Real.rpow_def_of_pos hq]
    unfold AuxE2.wf
    ring
  obtain ⟨Is, hIs⟩ : ∃ Is, ∀ μ ∈ Ioo (0 : ℝ) 1, topI κ (AuxE2.yf κ μ) + S.δ μ = Is :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun μ hμ => (hderiv0 μ hμ).differentiableAt.differentiableWithinAt)
      (fun μ hμ => (hderiv0 μ hμ).deriv)
  have hδpos : ∀ μ ∈ Ioo (0 : ℝ) 1, 0 < S.δ μ := by
    intro μ hμ
    have hμ2 : μ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
    have hle : 0 ≤ S.δ (μ / 2) := by
      apply le_of_tendsto (δ_tendsto S)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < μ / 2 by linarith [hμ.1])] with ν hν
      exact (hSmono ⟨hν.1, by linarith [hν.2, hμ.2]⟩ hμ2 hν.2).le
    exact lt_of_le_of_lt hle (hSmono hμ2 hμ (by linarith [hμ.1]))
  have hIpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < topI κ y := by
    intro y hy
    have hsub : uIcc 0 y ⊆ Ioo (-1) 1 := by
      intro x hx
      rw [mem_uIcc] at hx
      constructor <;> rcases hx with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (((AuxE2.topU_continuousOn hκ).mono hsub).intervalIntegrable)
      (fun x hx => AuxE2.topU_pos hκ ⟨by linarith [hx.1], by linarith [hx.2, hy.2]⟩) hy.1
  have hI0 : topI κ 0 = 0 := by simp [topI]
  have hIcont : ContinuousOn (topI κ) (Ioo (-1) 1) := fun y hy =>
    (AuxE2.topI_hasDerivAt hκ hy).continuousAt.continuousWithinAt
  have hImono : StrictMonoOn (topI κ) (Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (hIcont.mono (Ioo_subset_Ioo (by norm_num) le_rfl))
    intro y hy
    rw [interior_Ioo] at hy
    rw [(AuxE2.topI_hasDerivAt hκ ⟨by linarith [hy.1], hy.2⟩).deriv]
    exact AuxE2.topU_pos hκ ⟨by linarith [hy.1], hy.2⟩
  have hIs_y : ∀ y ∈ Ioo (0 : ℝ) 1, topI κ y = Is - S.δ (AuxE2.muf κ y) := by
    intro y hy
    have := hIs _ (AuxE2.muf_mem hκ hy)
    rw [AuxE2.yf_muf hκ hy] at this
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hIpos' : 0 < Is := by
    have h := hIs _ hhalf
    have := hδpos _ hhalf
    have := hIpos _ (AuxE2.yf_mem hκ hhalf)
    linarith
  have himg : topI κ '' Ioo 0 1 = Ioo 0 Is := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨hIpos y hy, by rw [hIs_y y hy]; linarith [hδpos _ (AuxE2.muf_mem hκ hy)]⟩
    · intro v hv
      have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), S.δ μ < Is - v ∧ μ ∈ Ioo (0 : ℝ) 1 :=
        ((δ_tendsto S).eventually (gt_mem_nhds (by linarith [hv.2]))).and
          (Ioo_mem_nhdsGT one_pos)
      obtain ⟨μ, hμ1, hμ2⟩ := hev.exists
      have hy1 := AuxE2.yf_mem hκ hμ2
      have hval : v ≤ topI κ (AuxE2.yf κ μ) := by have := hIs μ hμ2; linarith
      obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hy1.1.le
        (hIcont.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hy1.2]⟩))
        (⟨by rw [hI0]; exact hv.1.le, hval⟩ : v ∈ Icc (topI κ 0) (topI κ (AuxE2.yf κ μ)))
      refine ⟨y, ⟨?_, by linarith [hy.2, hy1.2]⟩, hyv⟩
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h, hI0] at hyv; linarith [hv.1]
      · exact h
  refine ⟨Is, hIpos', hImono, himg, ?_⟩
  intro E hE J hJ hJne hJsub
  have hG : ∀ s ∈ Ioo 0 1, (fun t => E (Is - t)) (S.δ s) = f s := by
    intro s hs
    show E (Is - S.δ s) = b / 2 * AuxE2.yf κ s
    rw [← hIs s hs, add_sub_cancel_right]
    exact hE _ (AuxE2.yf_mem hκ hs)
  have hJ' : IsOpen {t | Is - t ∈ J} := hJ.preimage (continuous_const.sub continuous_id)
  have hJ'ne : ({t | Is - t ∈ J} : Set ℝ).Nonempty := by
    obtain ⟨j, hj⟩ := hJne; exact ⟨Is - j, by simpa using hj⟩
  have hJ'sub : {t | Is - t ∈ J} ⊆ S.δ '' Ioo 0 1 := by
    intro t ht
    have h2 : Is - t ∈ topI κ '' Ioo 0 1 := himg ▸ hJsub ht
    obtain ⟨y, hy, hyt⟩ := h2
    refine ⟨AuxE2.muf κ y, AuxE2.muf_mem hκ hy, ?_⟩
    have := hIs_y y hy; linarith
  obtain ⟨h1, h2⟩ := hSmain (fun t => E (Is - t)) hG _ hJ' hJ'ne hJ'sub
  exact ⟨fun hd => h1 (AuxE2.dfinite_reflect E J Is hd),
    fun hd => h2 (AuxE2.dfiniteC_reflect E J Is hd)⟩

end HannayLean

