/- Section S4: assembly of the general theorem. -/
import HannayLean.Euler
import HannayLean.LeadingTerm

open Real Set Filter Topology Polynomial

namespace HannayLean

namespace AuxD

lemma mem_U (S : Setting) {s : ℝ} (hs : s ∈ Ioo 0 S.s0) : s ∈ Ioo (-S.s0) S.s0 :=
  ⟨by linarith [hs.1, S.hs0], hs.2⟩

lemma lam_eq (s : ℝ) : Setting.Lam s = -Real.log s := by
  simp [Setting.Lam, Real.log_inv]

lemma lam_fun : Setting.Lam = fun s => -Real.log s := funext lam_eq

lemma analyticAt_Lam {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ Setting.Lam s := by
  rw [lam_fun]; exact (analyticAt_log hs).neg

lemma analyticAt_δ (S : Setting) {s : ℝ} (hs : s ∈ Ioo 0 S.s0) : AnalyticAt ℝ S.δ s := by
  have h1 := S.hα s (mem_U S hs)
  have h2 := S.hβ s (mem_U S hs)
  show AnalyticAt ℝ (fun s => s * (S.α s + S.β s * Setting.Lam s)) s
  exact analyticAt_id.mul (h1.add (h2.mul (analyticAt_Lam hs.1)))

lemma analyticAt_D (S : Setting) {s : ℝ} (hs : s ∈ Ioo 0 S.s0) : AnalyticAt ℝ S.D s := by
  have h1 := S.hα s (mem_U S hs)
  have h2 := S.hβ s (mem_U S hs)
  have h1' := S.hα.deriv s (mem_U S hs)
  have h2' := S.hβ.deriv s (mem_U S hs)
  show AnalyticAt ℝ (fun s => (S.α s + s * deriv S.α s - S.β s)
    + (S.β s + s * deriv S.β s) * Setting.Lam s) s
  exact ((h1.add (analyticAt_id.mul h1')).sub h2).add
    ((h2.add (analyticAt_id.mul h2')).mul (analyticAt_Lam hs.1))

end AuxD

theorem hasDerivAt_δ (S : Setting) : ∀ s ∈ Ioo 0 S.s0, HasDerivAt S.δ (S.D s) s := by
  intro s hs
  have hU := AuxD.mem_U S hs
  have hs0 : s ≠ 0 := hs.1.ne'
  have ha : HasDerivAt S.α (deriv S.α s) s := ((S.hα s hU).differentiableAt).hasDerivAt
  have hb : HasDerivAt S.β (deriv S.β s) s := ((S.hβ s hU).differentiableAt).hasDerivAt
  have hL : HasDerivAt Setting.Lam (-s⁻¹) s := by
    rw [AuxD.lam_fun]; exact (Real.hasDerivAt_log hs0).neg
  have h := (hasDerivAt_id s).mul (ha.add (hb.mul hL))
  show HasDerivAt (fun s => s * (S.α s + S.β s * Setting.Lam s)) _ s
  convert h using 1
  simp only [Setting.D, Setting.B, Setting.A, id, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

theorem δ_tendsto (S : Setting) : Tendsto S.δ (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0:ℝ) ∈ Ioo (-S.s0) S.s0 := ⟨by linarith [S.hs0], S.hs0⟩
  have hc : ContinuousAt (fun s => s * S.α s - S.β s * (s * Real.log s)) 0 :=
    (continuousAt_id.mul (S.hα 0 h0).continuousAt).sub
      ((S.hβ 0 h0).continuousAt.mul Real.continuous_mul_log.continuousAt)
  have h1 := hc.tendsto
  have h2 : (0:ℝ) * S.α 0 - S.β 0 * (0 * Real.log 0) = 0 := by simp
  rw [h2] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr ?_
  intro s
  simp only [Setting.δ, AuxD.lam_eq]
  ring

theorem exists_s1 (S : Setting) : ∃ s1, 0 < s1 ∧ s1 ≤ S.s0 ∧ ∀ s ∈ Ioo 0 s1, 0 < S.D s := by
  have h0 : (0:ℝ) ∈ Ioo (-S.s0) S.s0 := ⟨by linarith [S.hs0], S.hs0⟩
  have hdα := S.hα.deriv 0 h0
  have hdβ := S.hβ.deriv 0 h0
  have hA : ContinuousAt S.A 0 :=
    (S.hβ 0 h0).continuousAt.add (continuousAt_id.mul hdβ.continuousAt)
  have hB : ContinuousAt S.B 0 :=
    ((S.hα 0 h0).continuousAt.add (continuousAt_id.mul hdα.continuousAt)).sub
      (S.hβ 0 h0).continuousAt
  have hA0 : 0 < S.A 0 := by simp [Setting.A, S.hβ0]
  have hL : Tendsto Setting.Lam (𝓝[>] 0) atTop := by
    rw [AuxD.lam_fun]; exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hAL : Tendsto (fun s => S.A s * Setting.Lam s) (𝓝[>] 0) atTop :=
    Tendsto.pos_mul_atTop hA0 (hA.tendsto.mono_left nhdsWithin_le_nhds) hL
  have hD : Tendsto S.D (𝓝[>] 0) atTop :=
    (hB.tendsto.mono_left nhdsWithin_le_nhds).add_atTop hAL
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hD.eventually_gt_atTop 0)
  exact ⟨min u S.s0, lt_min hu S.hs0, min_le_right _ _,
    fun s hs => hsub ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩⟩

namespace AuxD

variable {S : Setting} {s1 : ℝ}

lemma Θ_analytic (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h (Ioo 0 s1)) : AnalyticOnNhd ℝ (S.Θ h) (Ioo 0 s1) := by
  intro s hs
  have hs' : s ∈ Ioo 0 S.s0 := ⟨hs.1, lt_of_lt_of_le hs.2 hs1'⟩
  exact ((analyticAt_δ S hs').div (analyticAt_D S hs') (hD s hs).ne').mul (hh.deriv s hs)

lemma Θ_iter_analytic (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h (Ioo 0 s1)) : ∀ j : ℕ, AnalyticOnNhd ℝ (S.Θ^[j] h) (Ioo 0 s1)
  | 0 => hh
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact Θ_analytic hs1' hD (Θ_iter_analytic hs1' hD hh j)

lemma polyApply_analytic (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h (Ioo 0 s1)) (P : ℝ[X]) :
    AnalyticOnNhd ℝ (polyApply P S.Θ h) (Ioo 0 s1) := by
  unfold polyApply
  apply Finset.analyticOnNhd_fun_sum
  intro j _
  exact fun s hs => analyticAt_const.mul (Θ_iter_analytic hs1' hD hh j s hs)

lemma contDiffAt_of_comp (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s)
    {g h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Ioo 0 s1))
    (hgh : ∀ s ∈ Ioo 0 s1, g (S.δ s) = h s) {n : WithTop ℕ∞} {s : ℝ} (hs : s ∈ Ioo 0 s1) :
    ContDiffAt ℝ n g (S.δ s) := by
  have hs' : s ∈ Ioo 0 S.s0 := ⟨hs.1, lt_of_lt_of_le hs.2 hs1'⟩
  have hδ : HasDerivAt S.δ (S.D s) s := hasDerivAt_δ S s hs'
  have hδc : ContDiffAt ℝ n S.δ s := (analyticAt_δ S hs').contDiffAt
  have hstrict : HasStrictDerivAt S.δ (S.D s) s := by
    have := ((analyticAt_δ S hs').contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero
    rwa [hδ.deriv] at this
  have hne : S.D s ≠ 0 := (hD s hs).ne'
  obtain ⟨φ, hcoe, hsrc⟩ : ∃ φ : OpenPartialHomeomorph ℝ ℝ, (φ : ℝ → ℝ) = S.δ ∧ s ∈ φ.source :=
    ⟨_, rfl, (hstrict.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source⟩
  have htgt : S.δ s ∈ φ.target := by rw [← hcoe]; exact φ.map_source hsrc
  have hsymm : φ.symm (S.δ s) = s := by rw [← hcoe]; exact φ.left_inv hsrc
  have hσ : ContDiffAt ℝ n φ.symm (S.δ s) :=
    φ.contDiffAt_symm_deriv hne htgt (by rw [hsymm, hcoe]; exact hδ)
      (by rw [hsymm, hcoe]; exact hδc)
  have hcont : ContinuousAt φ.symm (S.δ s) := φ.continuousAt_symm htgt
  have hev1 : ∀ᶠ y in 𝓝 (S.δ s), y ∈ φ.target := φ.open_target.mem_nhds htgt
  have hev2 : ∀ᶠ y in 𝓝 (S.δ s), φ.symm y ∈ Ioo 0 s1 :=
    hcont.preimage_mem_nhds (by rw [hsymm]; exact isOpen_Ioo.mem_nhds hs)
  have heq : g =ᶠ[𝓝 (S.δ s)] (h ∘ φ.symm) := by
    filter_upwards [hev1, hev2] with y hy1 hy2
    simp only [Function.comp]
    rw [← hgh _ hy2]
    have := φ.right_inv hy1
    rw [hcoe] at this
    rw [this]
  have hhc : ContDiffAt ℝ n h (φ.symm (S.δ s)) := by rw [hsymm]; exact (hh s hs).contDiffAt
  exact (hhc.comp _ hσ).congr_of_eventuallyEq heq

lemma theta_comp (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s)
    {g h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Ioo 0 s1))
    (hgh : ∀ s ∈ Ioo 0 s1, g (S.δ s) = h s) :
    ∀ s ∈ Ioo 0 s1, thetaOp g (S.δ s) = S.Θ h s := by
  intro s hs
  have hs' : s ∈ Ioo 0 S.s0 := ⟨hs.1, lt_of_lt_of_le hs.2 hs1'⟩
  have hne : S.D s ≠ 0 := (hD s hs).ne'
  have hgd : DifferentiableAt ℝ g (S.δ s) :=
    (contDiffAt_of_comp hs1' hD hh hgh (n := 1) hs).differentiableAt one_ne_zero
  have hδ := hasDerivAt_δ S s hs'
  have h1 : HasDerivAt (g ∘ S.δ) (deriv g (S.δ s) * S.D s) s := hgd.hasDerivAt.comp s hδ
  have heq : h =ᶠ[𝓝 s] g ∘ S.δ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy using (hgh y hy).symm
  have h3 := (h1.congr_of_eventuallyEq heq).deriv
  simp only [thetaOp, Setting.Θ]
  rw [h3]
  field_simp

lemma theta_iter (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s)
    {g h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Ioo 0 s1))
    (hgh : ∀ s ∈ Ioo 0 s1, g (S.δ s) = h s) :
    ∀ j : ℕ, ∀ s ∈ Ioo 0 s1, (thetaOp^[j] g) (S.δ s) = (S.Θ^[j] h) s
  | 0 => hgh
  | j + 1 => by
    intro s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact theta_comp hs1' hD (Θ_iter_analytic hs1' hD hh j) (theta_iter hs1' hD hh hgh j) s hs

lemma polyApply_comp (hs1' : s1 ≤ S.s0) (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s)
    {g h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Ioo 0 s1))
    (hgh : ∀ s ∈ Ioo 0 s1, g (S.δ s) = h s) (P : ℝ[X]) :
    ∀ s ∈ Ioo 0 s1, polyApply P thetaOp g (S.δ s) = polyApply P S.Θ h s := by
  intro s hs
  unfold polyApply
  apply Finset.sum_congr rfl
  intro j _
  rw [theta_iter hs1' hD hh hgh j s hs]

end AuxD

/-- Section S4, the general theorem (Theorem S2). -/
theorem not_dfinite_S2 (S : Setting) (f : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f (Ioo (-S.s0) S.s0))
    (hfnc : ¬ ∀ᶠ s in 𝓝 0, f s = f 0) (s1 : ℝ) (hs1 : 0 < s1) (hs1' : s1 ≤ S.s0)
    (hD : ∀ s ∈ Ioo 0 s1, 0 < S.D s) :
    StrictMonoOn S.δ (Ioo 0 s1) ∧
      ∀ G : ℝ → ℝ, (∀ s ∈ Ioo 0 s1, G (S.δ s) = f s) →
        ∀ J : Set ℝ, IsOpen J → J.Nonempty → J ⊆ S.δ '' Ioo 0 s1 →
          ¬ DFiniteOn G J ∧ ¬ DFiniteOnC G J := by
  have hIs : ∀ {s}, s ∈ Ioo 0 s1 → s ∈ Ioo 0 S.s0 :=
    fun hs => ⟨hs.1, lt_of_lt_of_le hs.2 hs1'⟩
  have hIU : ∀ {s}, s ∈ Ioo 0 s1 → s ∈ Ioo (-S.s0) S.s0 := fun hs => AuxD.mem_U S (hIs hs)
  have hmono : StrictMonoOn S.δ (Ioo 0 s1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 s1)
    · intro s hs; exact (hasDerivAt_δ S s (hIs hs)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hasDerivAt_δ S s (hIs hs)).deriv]; exact hD s hs
  have hnn : ∀ s ∈ Ioo 0 s1, 0 ≤ S.δ s := by
    intro s hs
    apply le_of_tendsto (δ_tendsto S)
    filter_upwards [Ioo_mem_nhdsGT hs.1] with y hy
    exact (hmono ⟨hy.1, hy.2.trans hs.2⟩ hs hy.2).le
  have hpos : ∀ s ∈ Ioo 0 s1, 0 < S.δ s := by
    intro s hs
    have h2 : s / 2 ∈ Ioo 0 s1 := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
    exact lt_of_le_of_lt (hnn _ h2) (hmono h2 hs (by linarith [hs.1]))
  refine ⟨hmono, ?_⟩
  intro G hG J hJ hJne hJsub
  have hfI : AnalyticOnNhd ℝ f (Ioo 0 s1) := fun s hs => hf s (hIU hs)
  have hGsm : ContDiffOn ℝ (⊤ : ℕ∞) G J := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := hJsub ht
    exact (AuxD.contDiffAt_of_comp hs1' hD hfI hG hs).contDiffWithinAt
  have hreal : ¬ DFiniteOn G J := by
    intro hDF
    obtain ⟨n, p, hpn, hL⟩ := dfinite_sub_const G J hJ hGsm (f 0) hDF
    obtain ⟨a0, a1, P, ha01, hPa0, hE⟩ := euler_expand n p hpn
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun s => f s - f 0 := ⟨_, rfl⟩
    have hg : AnalyticOnNhd ℝ g (Ioo (-S.s0) S.s0) := by
      rw [hgdef]; exact fun s hs => (hf s hs).sub analyticAt_const
    have hgI : AnalyticOnNhd ℝ g (Ioo 0 s1) := fun s hs => hg s (hIU hs)
    have hGg : ∀ s ∈ Ioo 0 s1, (fun x => G x - f 0) (S.δ s) = g s := by
      intro s hs; simp [hgdef, hG s hs]
    have hG'sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G x - f 0) J := hGsm.sub contDiffOn_const
    have hg0 : g 0 = 0 := by simp [hgdef]
    have hgnc : ¬ ∀ᶠ s in 𝓝 0, g s = 0 := by
      intro h; apply hfnc
      filter_upwards [h] with s hs
      rw [hgdef] at hs; simp only at hs; linarith
    obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ → ℝ, Z = fun s =>
        ∑ a ∈ Finset.Icc a0 a1, S.δ s ^ (a - a0) * polyApply (P a) S.Θ g s := ⟨_, rfl⟩
    have hZan : AnalyticOnNhd ℝ Z (Ioo 0 s1) := by
      rw [hZdef]
      apply Finset.analyticOnNhd_fun_sum
      intro a _ s hs
      exact ((AuxD.analyticAt_δ S (hIs hs)).pow _).mul
        (AuxD.polyApply_analytic hs1' hD hgI (P a) s hs)
    have hZW : ∀ s ∈ Ioo 0 s1, S.δ s ∈ J → Z s = 0 := by
      intro s hs hsJ
      have h1 := hE J hJ _ hG'sm (S.δ s) hsJ
      rw [hL (S.δ s) hsJ, mul_zero] at h1
      have h2 : ∑ a ∈ Finset.Icc a0 a1, S.δ s ^ a * polyApply (P a) S.Θ g s = 0 := by
        rw [h1]; apply Finset.sum_congr rfl; intro a _
        rw [AuxD.polyApply_comp hs1' hD hgI hGg (P a) s hs]
      have h3 : S.δ s ^ a0 * Z s = 0 := by
        rw [← h2, hZdef, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a ha
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.1 ha).1]
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (hpos s hs).ne')
    obtain ⟨t, ht⟩ := hJne
    obtain ⟨s, hs, rfl⟩ := hJsub ht
    have hev : Z =ᶠ[𝓝 s] 0 := by
      have hc : ContinuousAt S.δ s := (hasDerivAt_δ S s (hIs hs)).continuousAt
      filter_upwards [isOpen_Ioo.mem_nhds hs, hc.preimage_mem_nhds (hJ.mem_nhds ht)]
        with y hy1 hy2
      exact hZW y hy1 hy2
    have hZ0 := hZan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hs hev
    obtain ⟨s', hs', hne⟩ := key_nonvanishing S g hg hg0 hgnc a0 a1 ha01 P hPa0 s1 hs1
    apply hne
    have := hZ0 hs'
    rw [hZdef] at this
    simpa using this
  exact ⟨hreal, fun h => hreal (dfiniteC_to_real G J h)⟩

end HannayLean

