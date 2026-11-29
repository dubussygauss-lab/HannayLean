/- Euler form (S20) and two closure properties of D-finite functions. -/
import HannayLean.Defs

open Real Set Filter Topology Polynomial

namespace HannayLean.AuxA

lemma polyApply_eq_range (P : ℝ[X]) (T : (ℝ → ℝ) → (ℝ → ℝ)) (g : ℝ → ℝ) (x : ℝ) {N : ℕ}
    (hN : P.natDegree < N) :
    polyApply P T g x = ∑ j ∈ Finset.range N, P.coeff j * (T^[j] g) x := by
  unfold polyApply
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

noncomputable def polyApplyL (T : (ℝ → ℝ) → (ℝ → ℝ)) (g : ℝ → ℝ) (x : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := polyApply P T g x
  map_add' P Q := by
    have h1 : P.natDegree < P.natDegree + Q.natDegree + 1 := by omega
    have h2 : Q.natDegree < P.natDegree + Q.natDegree + 1 := by omega
    have h3 : (P + Q).natDegree < P.natDegree + Q.natDegree + 1 :=
      lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
    rw [polyApply_eq_range _ _ _ _ h1, polyApply_eq_range _ _ _ _ h2,
      polyApply_eq_range _ _ _ _ h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_add, add_mul]
  map_smul' c P := by
    have h1 : P.natDegree < P.natDegree + 1 := by omega
    have h3 : (c • P).natDegree < P.natDegree + 1 :=
      lt_of_le_of_lt (natDegree_smul_le _ _) (by omega)
    rw [polyApply_eq_range _ _ _ _ h1, polyApply_eq_range _ _ _ _ h3, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

lemma polyApplyL_apply (T : (ℝ → ℝ) → (ℝ → ℝ)) (g : ℝ → ℝ) (x : ℝ) (P : ℝ[X]) :
    polyApplyL T g x P = polyApply P T g x := rfl

lemma polyApply_mul_X (P : ℝ[X]) (T : (ℝ → ℝ) → (ℝ → ℝ)) (g : ℝ → ℝ) (x : ℝ) :
    polyApply (P * X) T g x = polyApply P T (T g) x := by
  have h1 : P.natDegree < P.natDegree + 1 := by omega
  have h3 : (P * X).natDegree < P.natDegree + 1 + 1 :=
    by
    have := natDegree_mul_le (p := P) (q := X)
    rw [natDegree_X] at this; omega
  rw [polyApply_eq_range _ _ _ _ h1, polyApply_eq_range _ _ _ _ h3, Finset.sum_range_succ',
    coeff_mul_X_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_X, Function.iterate_succ_apply]

lemma smooth_deriv_iter (U : Set ℝ) (hU : IsOpen U) (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (deriv^[k] G) U := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ((contDiffOn_infty_iff_deriv_of_isOpen hU).mp ih).2

lemma smooth_theta (U : Set ℝ) (hU : IsOpen U) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) : ContDiffOn ℝ (⊤ : ℕ∞) (thetaOp g) U := by
  have := ((contDiffOn_infty_iff_deriv_of_isOpen hU).mp hg).2
  exact contDiffOn_id.mul this

lemma smooth_theta_iter (U : Set ℝ) (hU : IsOpen U) (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (thetaOp^[k] G) U := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_theta U hU _ ih

lemma diffAt_of_smooth {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)

lemma polyApply_theta_comm (U : Set ℝ) (hU : IsOpen U) (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (Q : ℝ[X]) (x : ℝ) (hx : x ∈ U) :
    polyApply Q thetaOp (thetaOp G) x = thetaOp (polyApply Q thetaOp G) x := by
  have hd : ∀ j, DifferentiableAt ℝ (thetaOp^[j] G) x := fun j =>
    diffAt_of_smooth hU (smooth_theta_iter U hU G hG j) hx
  show _ = x * deriv (fun y => ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (thetaOp^[j] G) y) x
  rw [deriv_fun_sum (fun j _ => (hd j).const_mul _), Finset.mul_sum]
  unfold polyApply
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv_const_mul _ (hd j), ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  simp only [thetaOp]; ring


theorem euler_iter (U : Set ℝ) (hU : IsOpen U) (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (k : ℕ) :
    ∀ x ∈ U, x ^ k * iteratedDeriv k G x = polyApply (descPochhammer ℝ k) thetaOp G x := by
  induction k with
  | zero =>
    intro x _
    simp [polyApply]
  | succ k ih =>
    intro x hx
    have e1 : descPochhammer ℝ (k + 1) = descPochhammer ℝ k * X - (k : ℝ) • descPochhammer ℝ k := by
      rw [descPochhammer_succ_right, mul_sub, smul_eq_C_mul, C_eq_natCast, mul_comm (k : ℝ[X])]
    rw [← polyApplyL_apply, e1, map_sub, map_smul, polyApplyL_apply, polyApplyL_apply,
      polyApply_mul_X, polyApply_theta_comm U hU G hG _ x hx, ← ih x hx, smul_eq_mul]
    have hev : polyApply (descPochhammer ℝ k) thetaOp G =ᶠ[𝓝 x]
        fun y => y ^ k * iteratedDeriv k G y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (ih y hy).symm
    have hd : DifferentiableAt ℝ (iteratedDeriv k G) x := by
      rw [iteratedDeriv_eq_iterate]
      exact diffAt_of_smooth hU (smooth_deriv_iter U hU G hG k) hx
    show _ = x * deriv (polyApply (descPochhammer ℝ k) thetaOp G) x - _
    rw [hev.deriv_eq, deriv_fun_mul (differentiableAt_pow k) hd, deriv_pow_field, iteratedDeriv_succ]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring


noncomputable def qk (n : ℕ) (p : ℕ → ℝ[X]) (k : ℕ) : ℝ[X] := p k * X ^ (n - k)

noncomputable def Mb (n : ℕ) (p : ℕ → ℝ[X]) : ℕ := ∑ k ∈ Finset.range (n + 1), (qk n p k).natDegree

noncomputable def Pa (n : ℕ) (p : ℕ → ℝ[X]) (a : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), (qk n p k).coeff a • descPochhammer ℝ k

lemma Pa_coeff_n (n : ℕ) (p : ℕ → ℝ[X]) (a : ℕ) : (Pa n p a).coeff n = (p n).coeff a := by
  unfold Pa
  rw [finset_sum_coeff, Finset.sum_eq_single n]
  · rw [coeff_smul, smul_eq_mul, qk, Nat.sub_self, pow_zero, mul_one]
    have := (monic_descPochhammer ℝ n).coeff_natDegree
    rw [descPochhammer_natDegree] at this
    rw [this, mul_one]
  · intro k hk hkn
    simp only [Finset.mem_range] at hk
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (p := descPochhammer ℝ k)
      (by rw [descPochhammer_natDegree]; omega), smul_zero]
  · intro h; simp at h

lemma qk_le_Mb (n : ℕ) (p : ℕ → ℝ[X]) (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
    (qk n p k).natDegree ≤ Mb n p :=
  Finset.single_le_sum (f := fun k => (qk n p k).natDegree) (fun _ _ => Nat.zero_le _) hk

lemma expand_range (n : ℕ) (p : ℕ → ℝ[X]) (U : Set ℝ) (hU : IsOpen U) (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (x : ℝ) (hx : x ∈ U) :
    x ^ n * ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k G x
      = ∑ a ∈ Finset.range (Mb n p + 1), x ^ a * polyApply (Pa n p a) thetaOp G x := by
  have step1 : x ^ n * ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k G x
      = ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (Mb n p + 1),
          x ^ a * ((qk n p k).coeff a * polyApply (descPochhammer ℝ k) thetaOp G x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← euler_iter U hU G hG k x hx]
    have hlt : (qk n p k).natDegree < Mb n p + 1 := Nat.lt_succ_of_le (qk_le_Mb n p k hk)
    have := eval_eq_sum_range' hlt x
    have e : ∑ a ∈ Finset.range (Mb n p + 1), x ^ a * ((qk n p k).coeff a * (x ^ k * iteratedDeriv k G x))
        = (qk n p k).eval x * (x ^ k * iteratedDeriv k G x) := by
      rw [this, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [e, qk, eval_mul, eval_pow, eval_X,
      show x ^ n = x ^ (n - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
    ring
  rw [step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← polyApplyL_apply, Pa, map_sum]
  simp only [map_smul, polyApplyL_apply, smul_eq_mul]

noncomputable def reP (f : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i).re * X ^ i

noncomputable def imP (f : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i).im * X ^ i

lemma reP_coeff (f : ℂ[X]) (j : ℕ) : (reP f).coeff j = (f.coeff j).re := by
  unfold reP
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_re]

lemma imP_coeff (f : ℂ[X]) (j : ℕ) : (imP f).coeff j = (f.coeff j).im := by
  unfold imP
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_im]

lemma reP_eval (f : ℂ[X]) (x : ℝ) : (reP f).eval x = (f.eval (x : ℂ)).re := by
  rw [eval_eq_sum_range (p := f), Complex.re_sum, reP, eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

lemma imP_eval (f : ℂ[X]) (x : ℝ) : (imP f).eval x = (f.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range (p := f), Complex.im_sum, imP, eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.im_mul_ofReal]

end HannayLean.AuxA

namespace HannayLean

open HannayLean.AuxA

/-- `δ^k d^k/dδ^k = [θ]_k` with `[X]_k = X(X-1)⋯(X-k+1)` (`descPochhammer`). -/
theorem euler_iteratedDeriv (U : Set ℝ) (hU : IsOpen U) (G : ℝ → ℝ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U) (k : ℕ) :
    ∀ x ∈ U, x ^ k * iteratedDeriv k G x = polyApply (descPochhammer ℝ k) thetaOp G x := by
  exact euler_iter U hU G hG k

/-- Euler form (S20): `δ^n L = Σ_a δ^a P_a(θ_δ)` with some `P_{a0} ≠ 0`. -/
theorem euler_expand (n : ℕ) (p : ℕ → ℝ[X]) (hp : p n ≠ 0) :
    ∃ (a0 a1 : ℕ) (P : ℕ → ℝ[X]), a0 ≤ a1 ∧ P a0 ≠ 0 ∧
      ∀ (U : Set ℝ), IsOpen U → ∀ (G : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) G U → ∀ x ∈ U,
        x ^ n * ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k G x
          = ∑ a ∈ Finset.Icc a0 a1, x ^ a * polyApply (P a) thetaOp G x := by
  have hex : ∃ a, Pa n p a ≠ 0 := by
    refine ⟨(p n).natDegree, fun h => ?_⟩
    have := Pa_coeff_n n p (p n).natDegree
    rw [h, coeff_zero] at this
    exact (leadingCoeff_ne_zero.mpr hp) this.symm
  classical
  refine ⟨Nat.find hex, Mb n p, Pa n p, ?_, Nat.find_spec hex, ?_⟩
  · refine (Nat.find_min' hex (m := (p n).natDegree) ?_).trans ?_
    · intro h
      have := Pa_coeff_n n p (p n).natDegree
      rw [h, coeff_zero] at this
      exact (leadingCoeff_ne_zero.mpr hp) this.symm
    · have := qk_le_Mb n p n (by simp)
      simpa [qk] using this
  · intro U hU G hG x hx
    rw [expand_range n p U hU G hG x hx]
    symm
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢; omega
    · intro a ha ha'
      simp only [Finset.mem_Icc, Finset.mem_range, not_and_or, not_le] at ha ha'
      have hlt : a < Nat.find hex := by omega
      rw [not_not.mp (Nat.find_min hex hlt)]
      simp [polyApply]

/-- Closure under adding constants (Section S2). -/
theorem dfinite_sub_const (G : ℝ → ℝ) (J : Set ℝ) (hJ : IsOpen J)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G J) (c : ℝ) (h : DFiniteOn G J) :
    DFiniteOn (fun x => G x - c) J := by
  obtain ⟨n, p, hpn, hL⟩ := h
  set H : ℝ → ℝ := fun x => G x - c with hHdef
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H J := hG.sub contDiffOn_const
  have hDH : ∀ k, iteratedDeriv (k + 1) H = iteratedDeriv (k + 1) G := by
    intro k
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hHdef, deriv_sub_const_fun]
  have hLH : ∀ x ∈ J, ∑ k ∈ Finset.range (n + 1), (p k).eval x * iteratedDeriv k H x
      = -c * (p 0).eval x := by
    intro x hx
    have h0 := hL x hx
    rw [Finset.sum_range_succ'] at h0 ⊢
    simp only [hDH, iteratedDeriv_zero] at h0 ⊢
    simp only [hHdef]
    linear_combination h0
  by_cases hp0 : p 0 = 0
  · refine ⟨n, p, hpn, fun x hx => ?_⟩
    rw [hLH x hx, hp0, eval_zero, mul_zero]
  · let p' : ℕ → ℝ[X] := fun k =>
      (if k < n + 1 then p 0 * derivative (p k) - derivative (p 0) * p k else 0) +
        (if k = 0 then 0 else p 0 * p (k - 1))
    refine ⟨n + 1, p', ?_, fun x hx => ?_⟩
    · simp only [p', lt_irrefl, if_false, zero_add, Nat.add_sub_cancel, Nat.succ_ne_zero]
      exact mul_ne_zero hp0 hpn
    have hd : ∀ k, DifferentiableAt ℝ (iteratedDeriv k H) x := by
      intro k
      rw [iteratedDeriv_eq_iterate]
      exact diffAt_of_smooth hJ (smooth_deriv_iter J hJ H hH k) hx
    set F : ℝ → ℝ := fun y => ∑ k ∈ Finset.range (n + 1), (p k).eval y * iteratedDeriv k H y
      with hFdef
    have hF : F =ᶠ[𝓝 x] fun y => -c * (p 0).eval y :=
      Filter.eventually_of_mem (hJ.mem_nhds hx) fun y hy => hLH y hy
    have hderiv1 : deriv F x = -c * (derivative (p 0)).eval x := by
      rw [hF.deriv_eq, deriv_const_mul _ (Polynomial.differentiableAt _), Polynomial.deriv]
    have hderiv2 : deriv F x = ∑ k ∈ Finset.range (n + 1),
        ((derivative (p k)).eval x * iteratedDeriv k H x +
          (p k).eval x * iteratedDeriv (k + 1) H x) := by
      have hdk : ∀ k ∈ Finset.range (n + 1),
          DifferentiableAt ℝ (fun y => (p k).eval y * iteratedDeriv k H y) x :=
        fun k _ => (Polynomial.differentiableAt _).mul (hd k)
      rw [hFdef, deriv_fun_sum hdk]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [deriv_fun_mul (Polynomial.differentiableAt _) (hd k), Polynomial.deriv,
        iteratedDeriv_succ]
    have hev : ∀ k, (p' k).eval x =
        (if k < n + 1 then (p 0).eval x * (derivative (p k)).eval x -
          (derivative (p 0)).eval x * (p k).eval x else 0) +
        (if k = 0 then 0 else (p 0).eval x * (p (k - 1)).eval x) := by
      intro k
      simp only [p', eval_add]
      split_ifs <;> simp
    have key : ∑ k ∈ Finset.range (n + 1 + 1), (p' k).eval x * iteratedDeriv k H x
        = (p 0).eval x * deriv F x - (derivative (p 0)).eval x * F x := by
      simp only [hev, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun k => (if k < n + 1 then _ else 0) * _),
        Finset.sum_range_succ' (fun k => (if k = 0 then 0 else _) * _)]
      simp only [lt_irrefl, if_false, zero_mul, add_zero, if_true, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]]
      rw [hderiv2, hFdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [key, hderiv1, show F x = -c * (p 0).eval x from hLH x hx]
    ring

/-- Complex coefficients reduce to real ones for a real function. -/
theorem dfiniteC_to_real (G : ℝ → ℝ) (J : Set ℝ) (h : DFiniteOnC G J) : DFiniteOn G J := by
  obtain ⟨n, p, hpn, hL⟩ := h
  by_cases hre : reP (p n) = 0
  · have him : imP (p n) ≠ 0 := by
      intro him
      apply hpn
      ext j
      apply Complex.ext
      · rw [← reP_coeff, hre]; simp
      · rw [← imP_coeff, him]; simp
    refine ⟨n, fun k => imP (p k), him, fun x hx => ?_⟩
    have := congrArg Complex.im (hL x hx)
    rw [Complex.im_sum, Complex.zero_im] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_mul_ofReal, imP_eval]
  · refine ⟨n, fun k => reP (p k), hre, fun x hx => ?_⟩
    have := congrArg Complex.re (hL x hx)
    rw [Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_mul_ofReal, reP_eval]

end HannayLean

