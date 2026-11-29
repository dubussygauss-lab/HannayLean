/- Section S6 of the supplement: the pendulum, conditional on DLMF 19.12.1. -/
import HannayLean.Top

open Real Set Filter Topology Polynomial MeasureTheory

namespace HannayLean

/-- Action of the pendulum `H = p²/2 - ω₀² cos φ` as the integral of `T/(2π) = 2K(k²)/(π ω₀)`
from the bottom `E = -ω₀²`, with `k² = (E + ω₀²)/(2ω₀²)`. -/
noncomputable def pendI (ω0 E : ℝ) : ℝ :=
  ∫ e in (-ω0 ^ 2)..E, 2 * ellK ((e + ω0 ^ 2) / (2 * ω0 ^ 2)) / (π * ω0)

namespace AuxP

noncomputable def pendU (ω0 e : ℝ) : ℝ := 2 * ellK ((e + ω0 ^ 2) / (2 * ω0 ^ 2)) / (π * ω0)

noncomputable def ef (ω0 μ : ℝ) : ℝ := ω0 ^ 2 * (1 - 2 * μ)

noncomputable def muf (ω0 e : ℝ) : ℝ := (ω0 ^ 2 - e) / (2 * ω0 ^ 2)

lemma pendI_eq (ω0 : ℝ) : pendI ω0 = fun E => ∫ e in (-ω0 ^ 2)..E, pendU ω0 e := rfl

lemma arg_lt_one {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e < ω0 ^ 2) :
    (e + ω0 ^ 2) / (2 * ω0 ^ 2) < 1 := by
  have hw : 0 < ω0 ^ 2 := pow_pos hω0 2
  rw [div_lt_one (by positivity)]; linarith

lemma pendU_continuousAt {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e < ω0 ^ 2) :
    ContinuousAt (pendU ω0) e := by
  have hM : ContinuousAt (fun e : ℝ => (e + ω0 ^ 2) / (2 * ω0 ^ 2)) e :=
    (continuousAt_id.add continuousAt_const).div_const _
  have hE : ContinuousAt (fun z => ellK ((z + ω0 ^ 2) / (2 * ω0 ^ 2))) e :=
    ContinuousAt.comp (g := ellK) (AuxE2.ellK_continuousAt (arg_lt_one hω0 he)) hM
  unfold pendU
  exact (continuousAt_const.mul hE).div_const _

lemma pendU_pos {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e < ω0 ^ 2) : 0 < pendU ω0 e := by
  have := AuxE2.ellK_pos (arg_lt_one hω0 he)
  have := Real.pi_pos
  unfold pendU
  positivity

lemma pendU_continuousOn {ω0 : ℝ} (hω0 : 0 < ω0) : ContinuousOn (pendU ω0) (Iio (ω0 ^ 2)) :=
  fun _ he => (pendU_continuousAt hω0 he).continuousWithinAt

lemma uIcc_sub {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e < ω0 ^ 2) :
    uIcc (-ω0 ^ 2) e ⊆ Iio (ω0 ^ 2) := by
  intro x hx
  rw [mem_uIcc] at hx
  have hw := pow_pos hω0 2
  show x < ω0 ^ 2
  rcases hx with h | h <;> linarith [h.1, h.2]

lemma pendI_hasDerivAt {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e < ω0 ^ 2) :
    HasDerivAt (pendI ω0) (pendU ω0 e) e := by
  rw [pendI_eq]
  exact intervalIntegral.integral_hasDerivAt_right
    ((pendU_continuousOn hω0).mono (uIcc_sub hω0 he)).intervalIntegrable
    ((pendU_continuousOn hω0).stronglyMeasurableAtFilter isOpen_Iio e he)
    (pendU_continuousAt hω0 he)

lemma pendI_pos {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e ∈ Ioo (-ω0 ^ 2) (ω0 ^ 2)) :
    0 < pendI ω0 e := by
  show 0 < ∫ x in (-ω0 ^ 2)..e, pendU ω0 x
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((pendU_continuousOn hω0).mono (uIcc_sub hω0 he.2)).intervalIntegrable
    (fun x hx => pendU_pos hω0 (by linarith [hx.2, he.2])) he.1

lemma ef_mem {ω0 μ : ℝ} (hω0 : 0 < ω0) (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    ef ω0 μ ∈ Ioo (-ω0 ^ 2) (ω0 ^ 2) := by
  have hw := pow_pos hω0 2
  unfold ef
  constructor <;> nlinarith [mul_pos hw hμ.1, mul_pos hw (sub_pos.2 hμ.2)]

lemma muf_mem {ω0 e : ℝ} (hω0 : 0 < ω0) (he : e ∈ Ioo (-ω0 ^ 2) (ω0 ^ 2)) :
    muf ω0 e ∈ Ioo (0 : ℝ) 1 := by
  have hw := pow_pos hω0 2
  unfold muf
  constructor
  · exact div_pos (by linarith [he.2]) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith [he.1]

lemma ef_muf {ω0 e : ℝ} (hω0 : 0 < ω0) : ef ω0 (muf ω0 e) = e := by
  have hw : ω0 ^ 2 ≠ 0 := (pow_pos hω0 2).ne'
  unfold ef muf
  field_simp
  ring

lemma ef_hasDerivAt (ω0 μ : ℝ) : HasDerivAt (ef ω0) (ω0 ^ 2 * (-2)) μ := by
  have := (((hasDerivAt_id μ).const_mul (2 : ℝ)).const_sub (1 : ℝ)).const_mul (ω0 ^ 2)
  unfold ef
  convert this using 1
  ring

end AuxP

/-- Section S6: the energy of the pendulum as a function of its action is D-finite on no
open interval of librational actions. -/
theorem pendulum_conditional (hK : DLMF_19_12_1) (ω0 : ℝ) (hω0 : 0 < ω0) :
    ∃ Is : ℝ, 0 < Is ∧ StrictMonoOn (pendI ω0) (Ioo (-ω0 ^ 2) (ω0 ^ 2)) ∧
      pendI ω0 '' Ioo (-ω0 ^ 2) (ω0 ^ 2) = Ioo 0 Is ∧
      ∀ E : ℝ → ℝ, (∀ e ∈ Ioo (-ω0 ^ 2) (ω0 ^ 2), E (pendI ω0 e) = e) →
        ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ Ioo 0 Is →
          ¬ DFiniteOn E J ∧ ¬ DFiniteOnC E J := by
  obtain ⟨F, H, hF, hH, hF0, hFH⟩ := hK
  have hw : 0 < ω0 ^ 2 := pow_pos hω0 2
  have hπ : 0 < π := Real.pi_pos
  have hcpos : 0 < 4 * ω0 / π := by positivity
  have hAt : AnalyticOnNhd ℝ (fun t => 4 * ω0 / π * (F t / 2)) (Ioo (-1) 1) :=
    analyticOnNhd_const.mul hF.div_const
  have hBt : AnalyticOnNhd ℝ (fun t => 4 * ω0 / π * H t) (Ioo (-1) 1) :=
    analyticOnNhd_const.mul hH
  obtain ⟨α, β, hα, hβ, hβ0, -, hode⟩ := exists_alpha_beta 1 one_pos _ _ hAt hBt
  have hA0 : 0 < 4 * ω0 / π * (F 0 / 2) := by rw [hF0]; positivity
  let S : Setting := ⟨1, one_pos, α, β, hα, hβ, by rw [hβ0]; exact hA0⟩
  have hSD : ∀ μ ∈ Ioo (0 : ℝ) 1, S.D μ = 4 * ω0 / π * ellK (1 - μ) := by
    intro μ hμ
    have h := hode μ ⟨by linarith [hμ.1], hμ.2⟩
    simp only [Setting.D, Setting.A, Setting.B, Setting.Lam, S]
    rw [h.1, h.2, hFH μ hμ]; ring
  have hSDpos : ∀ μ ∈ Ioo (0 : ℝ) 1, 0 < S.D μ := by
    intro μ hμ; rw [hSD μ hμ]
    exact mul_pos hcpos (AuxE2.ellK_pos (by linarith [hμ.1]))
  have hf_an : AnalyticOnNhd ℝ (AuxP.ef ω0) (Ioo (-S.s0) S.s0) := by
    intro t _
    unfold AuxP.ef
    exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hfnc : ¬ ∀ᶠ s in 𝓝 0, AuxP.ef ω0 s = AuxP.ef ω0 0 := by
    intro hev
    obtain ⟨s, hs1, hs2⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    simp only [AuxP.ef] at hs1
    nlinarith [mul_pos hw hs2.1]
  obtain ⟨hSmono, hSmain⟩ := not_dfinite_S2 S (AuxP.ef ω0) hf_an hfnc 1 one_pos le_rfl hSDpos
  have hderiv0 : ∀ μ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun μ => pendI ω0 (AuxP.ef ω0 μ) + S.δ μ) 0 μ := by
    intro μ hμ
    have he := AuxP.ef_mem hω0 hμ
    have h1 := (AuxP.pendI_hasDerivAt hω0 he.2).comp μ (AuxP.ef_hasDerivAt ω0 μ)
    have h2 := hasDerivAt_δ S μ hμ
    refine (h1.add h2).congr_deriv ?_
    rw [hSD μ hμ]
    have harg : (AuxP.ef ω0 μ + ω0 ^ 2) / (2 * ω0 ^ 2) = 1 - μ := by
      unfold AuxP.ef; field_simp; ring
    unfold AuxP.pendU
    rw [harg]
    field_simp
    ring
  obtain ⟨Is, hIs⟩ : ∃ Is, ∀ μ ∈ Ioo (0 : ℝ) 1, pendI ω0 (AuxP.ef ω0 μ) + S.δ μ = Is :=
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
  have hI0 : pendI ω0 (-ω0 ^ 2) = 0 := by simp [pendI]
  have hIcont : ContinuousOn (pendI ω0) (Iio (ω0 ^ 2)) := fun e he =>
    (AuxP.pendI_hasDerivAt hω0 he).continuousAt.continuousWithinAt
  have hImono : StrictMonoOn (pendI ω0) (Ioo (-ω0 ^ 2) (ω0 ^ 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hIcont.mono (fun x hx => hx.2))
    intro e he
    rw [interior_Ioo] at he
    rw [(AuxP.pendI_hasDerivAt hω0 he.2).deriv]
    exact AuxP.pendU_pos hω0 he.2
  have hIs_e : ∀ e ∈ Ioo (-ω0 ^ 2) (ω0 ^ 2), pendI ω0 e = Is - S.δ (AuxP.muf ω0 e) := by
    intro e he
    have := hIs _ (AuxP.muf_mem hω0 he)
    rw [AuxP.ef_muf hω0] at this
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hIpos' : 0 < Is := by
    have h := hIs _ hhalf
    have := hδpos _ hhalf
    have := AuxP.pendI_pos hω0 (AuxP.ef_mem hω0 hhalf)
    linarith
  have himg : pendI ω0 '' Ioo (-ω0 ^ 2) (ω0 ^ 2) = Ioo 0 Is := by
    apply Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨AuxP.pendI_pos hω0 he,
        by rw [hIs_e e he]; linarith [hδpos _ (AuxP.muf_mem hω0 he)]⟩
    · intro v hv
      have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), S.δ μ < Is - v ∧ μ ∈ Ioo (0 : ℝ) 1 :=
        ((δ_tendsto S).eventually (gt_mem_nhds (by linarith [hv.2]))).and
          (Ioo_mem_nhdsGT one_pos)
      obtain ⟨μ, hμ1, hμ2⟩ := hev.exists
      have he1 := AuxP.ef_mem hω0 hμ2
      have hval : v ≤ pendI ω0 (AuxP.ef ω0 μ) := by have := hIs μ hμ2; linarith
      obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc he1.1.le
        (hIcont.mono (fun x hx => lt_of_le_of_lt hx.2 he1.2))
        (⟨by rw [hI0]; exact hv.1.le, hval⟩ :
          v ∈ Icc (pendI ω0 (-ω0 ^ 2)) (pendI ω0 (AuxP.ef ω0 μ)))
      refine ⟨y, ⟨?_, lt_of_le_of_lt hy.2 he1.2⟩, hyv⟩
      rcases eq_or_lt_of_le hy.1 with h | h
      · rw [← h, hI0] at hyv; linarith [hv.1]
      · exact h
  refine ⟨Is, hIpos', hImono, himg, ?_⟩
  intro E hE J hJ hJne hJsub
  have hG : ∀ s ∈ Ioo 0 1, (fun t => E (Is - t)) (S.δ s) = AuxP.ef ω0 s := by
    intro s hs
    show E (Is - S.δ s) = AuxP.ef ω0 s
    rw [← hIs s hs, add_sub_cancel_right]
    exact hE _ (AuxP.ef_mem hω0 hs)
  have hJ' : IsOpen {t | Is - t ∈ J} := hJ.preimage (continuous_const.sub continuous_id)
  have hJ'ne : ({t | Is - t ∈ J} : Set ℝ).Nonempty := by
    obtain ⟨j, hj⟩ := hJne; exact ⟨Is - j, by simpa using hj⟩
  have hJ'sub : {t | Is - t ∈ J} ⊆ S.δ '' Ioo 0 1 := by
    intro t ht
    have h2 : Is - t ∈ pendI ω0 '' Ioo (-ω0 ^ 2) (ω0 ^ 2) := himg ▸ hJsub ht
    obtain ⟨e, he, het⟩ := h2
    refine ⟨AuxP.muf ω0 e, AuxP.muf_mem hω0 he, ?_⟩
    have := hIs_e e he; linarith
  obtain ⟨h1, h2⟩ := hSmain (fun t => E (Is - t)) hG _ hJ' hJ'ne hJ'sub
  exact ⟨fun hd => h1 (AuxE2.dfinite_reflect E J Is hd),
    fun hd => h2 (AuxE2.dfiniteC_reflect E J Is hd)⟩

end HannayLean

