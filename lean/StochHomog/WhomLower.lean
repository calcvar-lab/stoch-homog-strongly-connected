import StochHomog.SingularHomog

/-!
# Proposition 3.17 (a), lower bound: `c(ω)|ξ|ᵖ ≤ W_hom(ω,ξ)`

The paper uses the weak lower semicontinuity of `u ↦ ‖∇u‖_{Lᵖ(O)}`. We prove the needed
inequality directly by duality: if `û_n → u` in `Lᵖ(O)` with `∇u = ξ` and
`‖∇û_n‖_{Lᵖ(O)} ≤ R`, then `|ξ| 𝓛ᴺ(O) ≤ 𝓛ᴺ(O)^{1-1/p} R` (test `∇û_n` against
`θ v`, `θ ∈ C_c^∞(O)`, `0 ≤ θ ≤ 1`, and use the inner regularity of `𝓛ᴺ`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal Manifold ContDiff

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `∫_O ‖g‖ ≤ 𝓛ᴺ(O)^{1-1/p} ‖g‖_{Lᵖ(O)}`. -/
theorem integral_norm_le_eLpNorm {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {O : Set (Sp N)} (hOb : Bornology.IsBounded O) {g : Sp N → E}
    (hg : MemLp g p (volume.restrict O)) :
    ∫ x in O, ‖g x‖ ≤ (volume.real O) ^ (1 - 1 / p.toReal) *
      (eLpNorm g p (volume.restrict O)).toReal := by
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.2 hOt
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict O) hp1 hg.1
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h
  rw [integral_norm_eq_lintegral_enorm hg.1, ← eLpNorm_one_eq_lintegral_enorm]
  have hfin : eLpNorm g p (volume.restrict O) * volume O ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.2.ne (ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 ≤ p.toReal := by
        have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
      rw [sub_nonneg]; exact div_le_one_of_le₀ this (by linarith)) hOt)
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def, mul_comm] at this

/-- A smooth plateau function with values in `[0,1]`, equal to `1` on the compact `K`. -/
theorem exists_bump01 {K U : Set (Sp N)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x ∈ K, θ x = 1) ∧ ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  set t := cthickening (δ / 2) K
  have hKt : K ⊆ interior t :=
    (self_subset_thickening (by positivity) K).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Sp N)) (n := (⊤ : ℕ∞)) hK.isClosed hKt
  have htc : IsCompact t := hK.cthickening
  have hsupp : tsupport f ⊆ t :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hf0 x h)) isClosed_cthickening
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, htc.of_isClosed_subset isClosed_closure hsupp,
    hsupp.trans ((cthickening_subset_thickening' hδ (by linarith) K).trans hδU),
    fun x hx => (hf1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds,
    fun x => ⟨(hf01 x).1, (hf01 x).2⟩⟩

/-- **Weak lower semicontinuity, by duality**: if `û_n → u` in `Lᵖ(O)`, `∇u = ξ` and
`‖∇û_n‖_{Lᵖ(O)} ≤ R`, then `|ξ| 𝓛ᴺ(O) ≤ 𝓛ᴺ(O)^{1-1/p} R`. -/
theorem norm_mul_volume_le_of_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) {ξ : Mat m N}
    (u : W1p N m p O) (hu : ∀ x, u.grad x = ξ) (û : ℕ → W1p N m p O)
    (hconv : Tendsto (fun n => eLpNorm ((û n).toFun - u.toFun) p (volume.restrict O)) atTop
      (𝓝 0))
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ n, (eLpNorm (û n).grad p (volume.restrict O)).toReal ≤ R) :
    ‖ξ‖ * volume.real O ≤ (volume.real O) ^ (1 - 1 / p.toReal) * R := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.2 hOt
  set c := (volume.real O) ^ (1 - 1 / p.toReal)
  have hc0 : 0 ≤ c := Real.rpow_nonneg measureReal_nonneg _
  -- Step 1: testing with `θ v`
  have key1 : ∀ θ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ O →
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) → ∀ v : Sp N, (∫ y, θ y) * ‖ξ v‖ ≤ c * R * ‖v‖ := by
    intro θ hθ hθc hθO hθ01 v
    have hw : ∀ n, ∫ y, θ y • (û n).grad y v = -∫ y, fderiv ℝ θ y v • (û n).toFun y :=
      fun n => by rw [(û n).weak θ hθ hθc hθO v, neg_neg]
    have hwu : ∫ y, θ y • ξ v = -∫ y, fderiv ℝ θ y v • u.toFun y := by
      have := u.weak θ hθ hθc hθO v
      simp only [hu] at this
      rw [this, neg_neg]
    have hfc : Continuous fun y => fderiv ℝ θ y v :=
      (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfcs : HasCompactSupport fun y => fderiv ℝ θ y v :=
      hθc.mono' fun y hy => by
        by_contra h
        exact hy (fderiv_apply_eq_zero_of_notMem_tsupport h v)
    obtain ⟨B, hB⟩ := hfc.bounded_above_of_compact_support hfcs
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hint : ∀ w : W1p N m p O, Integrable fun y => fderiv ℝ θ y v • w.toFun y := fun w =>
      integrable_fderiv_smul (MemLp.integrableOn_compact hp1 w.memLp) hθ hθc hθO v
    -- convergence of the tested gradients
    have hlim : Tendsto (fun n => ∫ y, θ y • (û n).grad y v) atTop (𝓝 (∫ y, θ y • ξ v)) := by
      simp_rw [hw, hwu]
      refine Tendsto.neg ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n, ‖(∫ y, fderiv ℝ θ y v • (û n).toFun y) - ∫ y, fderiv ℝ θ y v • u.toFun y‖
          ≤ B * (c * (eLpNorm ((û n).toFun - u.toFun) p (volume.restrict O)).toReal) := by
        intro n
        rw [← integral_sub (hint (û n)) (hint u)]
        have hzero : ∀ y ∉ O, fderiv ℝ θ y v • (û n).toFun y - fderiv ℝ θ y v • u.toFun y = 0 :=
          fun y hy => by
            simp [fderiv_apply_eq_zero_of_notMem_tsupport (fun h => hy (hθO h)) v]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        have hm : MemLp ((û n).toFun - u.toFun) p (volume.restrict O) := (û n).memLp.sub u.memLp
        refine (norm_integral_le_of_norm_le ((hm.integrable hp1).norm.const_mul B)
          (Eventually.of_forall fun y => ?_)).trans ?_
        · rw [← smul_sub, norm_smul]
          exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_norm_le_eLpNorm hp1 hp hOb hm) hB0
      refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      simpa using (h0.const_mul c).const_mul B
    have hnorm : ∀ n, ‖∫ y, θ y • (û n).grad y v‖ ≤ c * R * ‖v‖ := by
      intro n
      have hzero : ∀ y ∉ O, θ y • (û n).grad y v = 0 := fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hθO h))]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      refine (norm_integral_le_of_norm_le
        (((û n).memLp_grad.integrable hp1).norm.mul_const ‖v‖)
        (Eventually.of_forall fun y => ?_)).trans ?_
      · rw [norm_smul, Real.norm_of_nonneg (hθ01 y).1]
        calc θ y * ‖(û n).grad y v‖ ≤ 1 * (‖(û n).grad y‖ * ‖v‖) :=
              mul_le_mul (hθ01 y).2 ((û n).grad y |>.le_opNorm v) (norm_nonneg _) zero_le_one
          _ = ‖(û n).grad y‖ * ‖v‖ := one_mul _
      · rw [integral_mul_const]
        refine mul_le_mul_of_nonneg_right ((integral_norm_le_eLpNorm hp1 hp hOb
          (û n).memLp_grad).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (hR n) hc0
    have hlimn := le_of_tendsto hlim.norm (Eventually.of_forall hnorm)
    rwa [integral_smul_const, norm_smul,
      Real.norm_of_nonneg (integral_nonneg fun y => (hθ01 y).1)] at hlimn
  -- Step 2: inner regularity
  have key2 : ∀ v : Sp N, ∀ r, r < volume.real O → r * ‖ξ v‖ ≤ c * R * ‖v‖ := by
    intro v r hr
    rcases lt_or_ge r 0 with hr0 | hr0
    · exact (mul_nonpos_of_nonpos_of_nonneg hr0.le (norm_nonneg _)).trans (by positivity)
    have hr' : ENNReal.ofReal r < volume O := by
      rwa [ENNReal.ofReal_lt_iff_lt_toReal hr0 hOt]
    obtain ⟨K, hKO, hKc, hKr⟩ := hOo.exists_lt_isCompact hr'
    obtain ⟨θ, hθ, hθc, hθO, hθ1, hθ01⟩ := exists_bump01 hKc hOo hKO
    have hθint : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
    have hK : r ≤ ∫ y, θ y := by
      have h1 : r ≤ volume.real K := by
        rw [measureReal_def]
        exact (ENNReal.ofReal_lt_iff_lt_toReal hr0 hKc.measure_lt_top.ne).1 hKr |>.le
      refine h1.trans ?_
      rw [← integral_indicator_one hKc.measurableSet]
      refine integral_mono ((integrable_indicator_iff hKc.measurableSet).2
        (integrableOn_const hKc.measure_lt_top.ne)) hθint fun y => ?_
      · by_cases hy : y ∈ K
        · simp [hy, hθ1 y hy]
        · simp [hy, (hθ01 y).1]
    exact (mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans (key1 θ hθ hθc hθO hθ01 v)
  -- Step 3
  have key3 : ∀ v : Sp N, volume.real O * ‖ξ v‖ ≤ c * R * ‖v‖ := by
    intro v
    by_contra h
    push Not at h
    have hpos : 0 < ‖ξ v‖ := by
      by_contra h0
      push Not at h0
      have : ‖ξ v‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this, mul_zero] at h
      exact absurd h (not_lt.2 (by positivity))
    obtain ⟨r, hr1, hr2⟩ := exists_between ((div_lt_iff₀ hpos).2 h)
    have := key2 v r hr2
    rw [div_lt_iff₀ hpos] at hr1
    linarith
  -- Step 4: the operator norm
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ volume.real O) with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · have : ‖ξ‖ ≤ c * R / volume.real O := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
      exact key3 v
    rwa [le_div_iff₀ hpos] at this

/-- From the duality estimate to the energy estimate:
if `|ξ| 𝓛ᴺ(O) ≤ 𝓛ᴺ(O)^{1-1/p} R` then `|ξ|ᵖ 𝓛ᴺ(O) ≤ Rᵖ`. -/
theorem rpow_norm_mul_volume_le {q V a R : ℝ} (hq : 1 ≤ q) (hV : 0 < V) (ha : 0 ≤ a)
    (hR : 0 ≤ R) (h : a * V ≤ V ^ (1 - 1 / q) * R) : a ^ q * V ≤ R ^ q := by
  have hq0 : 0 < q := by linarith
  have h1 : V ^ (1 - 1 / q) = V * V ^ (-(1 / q)) := by
    rw [sub_eq_add_neg, Real.rpow_add hV, Real.rpow_one]
  rw [h1, mul_assoc, mul_comm a, mul_le_mul_iff_right₀ hV] at h
  have h2 := Real.rpow_le_rpow ha h hq0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hV.le _) hR, ← Real.rpow_mul hV.le,
    neg_mul, one_div_mul_cancel hq0.ne', Real.rpow_neg_one] at h2
  calc a ^ q * V ≤ V⁻¹ * R ^ q * V := mul_le_mul_of_nonneg_right h2 hV.le
    _ = R ^ q := by field_simp

/-- **Proposition 3.17 (a), lower bound, along a sequence**: if `u_n ∈ W^{1,p}(O_{εₙ})` converge to
the affine function `x ↦ ξx` in `Lᵖ(O_{εₙ},O)` with energies `≤ E`, then
`α|ξ|ᵖ𝓛ᴺ(O) ≤ Cᵖ E`, `C` being the extension constant of (C₂). -/
theorem affine_lower_seq [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    (hR : CitedRellich (m := m) p O) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ) (ξ : Mat m N)
    (εs : ℕ → ℝ) (hεs : Tendsto εs atTop (𝓝[>] 0)) {C : ℝ≥0}
    (P : ∀ n, W1p N m p (Oe (εs n)) → W1p N m p O) (hP : ∀ n, IsExtension C (P n))
    (vs : ∀ n, W1p N m p (Oe (εs n)))
    (hvconv : Tendsto (fun n => eLpNorm ((vs n).toFun -
      (W1p.affine (p := p) hOb (0 : Tgt m) ξ 0).toFun) p (volume.restrict (Oe (εs n))))
      atTop (𝓝 0))
    (hvb : ∀ n, eLpNorm ((vs n).toFun - (W1p.affine (p := p) hOb (0 : Tgt m) ξ 0).toFun) p
      (volume.restrict (Oe (εs n))) ≤ 1)
    {E : ℝ≥0∞} (hEt : E < ⊤) (hIb : ∀ n, intEnergy W Oe (εs n) (vs n) ≤ E) :
    ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal * volume O ≤ (C : ℝ≥0∞) ^ p.toReal * E := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have hq0 : 0 < p.toReal := by linarith
  set u := W1p.affine (p := p) hOb (0 : Tgt m) ξ 0
  obtain ⟨û, hûd⟩ : ∃ û : ℕ → W1p N m p O, û = fun n => P n (vs n) := ⟨_, rfl⟩
  have hgradv : ∀ n, eLpNorm (vs n).grad p (volume.restrict (Oe (εs n))) ≤
      (ENNReal.ofReal α⁻¹ * E) ^ (1 / p.toReal) := by
    intro n
    refine eLpNorm_le_of_lintegral_le hp0 hp hα ?_
    calc ENNReal.ofReal α * ∫⁻ x in Oe (εs n), ‖(vs n).grad x‖ₑ ^ p.toReal
        = ∫⁻ x in Oe (εs n), ENNReal.ofReal α * ‖(vs n).grad x‖ₑ ^ p.toReal :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ intEnergy W Oe (εs n) (vs n) := lintegral_mono fun x => hC3 _ _ _
      _ ≤ E := hIb n
  have hfunv : ∀ n, eLpNorm (vs n).toFun p (volume.restrict (Oe (εs n))) ≤
      1 + eLpNorm u.toFun p (volume.restrict O) := by
    intro n
    have hmono : volume.restrict (Oe (εs n)) ≤ volume.restrict O :=
      Measure.restrict_mono (hsub _) le_rfl
    calc eLpNorm (vs n).toFun p (volume.restrict (Oe (εs n)))
        = eLpNorm (((vs n).toFun - u.toFun) + u.toFun) p (volume.restrict (Oe (εs n))) := by
          congr 1; abel
      _ ≤ eLpNorm ((vs n).toFun - u.toFun) p (volume.restrict (Oe (εs n))) +
          eLpNorm u.toFun p (volume.restrict (Oe (εs n))) :=
          eLpNorm_add_le ((vs n).memLp.1.sub (u.memLp.1.mono_measure hmono))
            (u.memLp.1.mono_measure hmono) hp1
      _ ≤ _ := add_le_add (hvb n) (eLpNorm_mono_measure _ hmono)
  set X := (ENNReal.ofReal α⁻¹ * E) ^ (1 / p.toReal)
  have hXt : X ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt.ne)
  set M₀ : ℝ≥0∞ := max (C * (1 + eLpNorm u.toFun p (volume.restrict O))) (C * X)
  have hM₀ : M₀ < ⊤ := max_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, u.memLp.2⟩))
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hXt.lt_top)
  have hûgrad : ∀ n, eLpNorm (û n).grad p (volume.restrict O) ≤ C * X := fun n => by
    rw [hûd]; exact ((hP n).bound_grad (vs n)).trans (by gcongr; exact hgradv n)
  have hûbd : ∀ n, eLpNorm (û n).toFun p (volume.restrict O) ≤ M₀ ∧
      eLpNorm (û n).grad p (volume.restrict O) ≤ M₀ := by
    intro n
    refine ⟨?_, (hûgrad n).trans (le_max_right _ _)⟩
    rw [hûd]
    exact ((hP n).bound (vs n)).trans ((mul_le_mul_of_nonneg_left (hfunv n)
      (by positivity)).trans (le_max_left _ _))
  -- Rellich and identification of the limit (as in Proposition 3.1)
  obtain ⟨φ₁, hφ₁, ŵ, hŵ⟩ := hR û ⟨M₀, hM₀, hûbd⟩
  have hεφ₁ : Tendsto (fun n => εs (φ₁ n)) atTop (𝓝[>] 0) := hεs.comp hφ₁.tendsto_atTop
  have hvŵ : Tendsto (fun n => eLpNorm ((vs (φ₁ n)).toFun - ŵ.toFun) p
      (volume.restrict (Oe (εs (φ₁ n))))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hŵ (fun _ => bot_le)
      (fun n => ?_)
    have heq : ((vs (φ₁ n)).toFun - ŵ.toFun) =ᵐ[volume.restrict (Oe (εs (φ₁ n)))]
        ((û (φ₁ n)).toFun - ŵ.toFun) := by
      rw [hûd]
      filter_upwards [(hP (φ₁ n)).eq_on (vs (φ₁ n))] with x hx
      simp only [Pi.sub_apply, hx]
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (hsub _) le_rfl)
  have hŵu : ŵ.toFun =ᵐ[volume.restrict O] u.toFun :=
    lpLimit_unique' hp1 hp hsub hD hεφ₁ (fun n => (vs (φ₁ n)).memLp.1) ŵ.memLp u.memLp hvŵ
      (hvconv.comp hφ₁.tendsto_atTop)
  have hconvu : Tendsto (fun n => eLpNorm ((û (φ₁ n)).toFun - u.toFun) p (volume.restrict O))
      atTop (𝓝 0) := by
    refine hŵ.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hŵu] with x hx
    simp only [Pi.sub_apply, hx]
  -- duality
  set R := ((C : ℝ≥0∞) * X).toReal
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hd := norm_mul_volume_le_of_tendsto hp hOo hOb u (fun _ => rfl) (fun n => û (φ₁ n))
    hconvu hR0 fun n => ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hXt)
      (hûgrad (φ₁ n))
  -- conversion
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ volume.real O) with hV0 | hVpos
  · have : volume O = 0 := by
      rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at hV0
      exact hV0.resolve_right hOt
    simp [this]
  have h2 := rpow_norm_mul_volume_le hq hVpos (norm_nonneg ξ) hR0 hd
  have hRq : R ^ p.toReal = (C : ℝ) ^ p.toReal * (α⁻¹ * E.toReal) := by
    simp only [R, X, ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (inv_nonneg.2 hα.le)]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  rw [hRq] at h2
  have hlhs : ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal * volume O =
      ENNReal.ofReal (α * (‖ξ‖ ^ p.toReal * volume.real O)) := by
    rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, measureReal_def,
      ENNReal.ofReal_toReal hOt, mul_assoc]
  have hrhs : (C : ℝ≥0∞) ^ p.toReal * E = ENNReal.ofReal ((C : ℝ) ^ p.toReal * E.toReal) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hEt.ne,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ENNReal.ofReal_coe_nnreal]
  rw [hlhs, hrhs]
  refine ENNReal.ofReal_le_ofReal ?_
  calc α * (‖ξ‖ ^ p.toReal * volume.real O) ≤ α * ((C : ℝ) ^ p.toReal * (α⁻¹ * E.toReal)) :=
        mul_le_mul_of_nonneg_left h2 hα.le
    _ = (C : ℝ) ^ p.toReal * E.toReal := by field_simp

/-- **Proposition 3.17 (a), lower bound**: with `C` the constant of (C₂),
`α|ξ|ᵖ 𝓛ᴺ(O) ≤ Cᵖ Γ(Lᵖ(O_ε,O))-limsup I_ε(x ↦ ξx)`. -/
theorem affine_lower [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ ξ : Mat m N,
      ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal * volume O ≤ (C : ℝ≥0∞) ^ p.toReal *
        GammaLimsupOe (intEnergy W Oe) (W1p.affine (p := p) hOb (0 : Tgt m) ξ 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq0 : 0 < p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rw [ENNReal.toReal_one] at this; linarith
  obtain ⟨C, hC0, c, -, hP⟩ := hC2
  refine ⟨C, hC0, fun ξ => ?_⟩
  unfold GammaLimsupOe
  rw [ENNReal.mul_iInf_of_ne (by positivity) (by simp)]
  refine le_iInf fun v => ?_
  rw [ENNReal.mul_iInf_of_ne (by positivity) (by simp)]
  refine le_iInf fun hv => ?_
  set M := limsup (fun ε => intEnergy W Oe ε (v ε)) (𝓝[>] 0)
  have hCq : (C : ℝ≥0∞) ^ p.toReal ≠ 0 := by positivity
  by_cases hM : M = ⊤
  · rw [hM, ENNReal.mul_top hCq]; exact le_top
  -- for every `E ∈ ]M,∞[`
  have key : ∀ E, M < E → E < ⊤ →
      ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal * volume O ≤ (C : ℝ≥0∞) ^ p.toReal * E := by
    intro E hME hEt
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ intEnergy W Oe ε (v ε) ≤ E ∧
        eLpNorm ((v ε).toFun - (W1p.affine (p := p) hOb (0 : Tgt m) ξ 0).toFun) p
          (volume.restrict (Oe ε)) ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin, eventually_lt_of_limsup_lt hME,
        hv.eventually (gt_mem_nhds zero_lt_one)] with ε h1 h2 h3
      exact ⟨h1, h2.le, h3.le⟩
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hseq.eventually hev)
    set εs : ℕ → ℝ := fun n => 1 / ((n + n₀ : ℕ) + 1 : ℝ)
    have hεs : Tendsto εs atTop (𝓝[>] 0) := hseq.comp (tendsto_add_atTop_nat n₀)
    have hεn : ∀ n, 0 < εs n ∧ intEnergy W Oe (εs n) (v (εs n)) ≤ E ∧
        eLpNorm ((v (εs n)).toFun - (W1p.affine (p := p) hOb (0 : Tgt m) ξ 0).toFun) p
          (volume.restrict (Oe (εs n))) ≤ 1 := fun n => hn₀ (n + n₀) (by omega)
    choose P hPe using fun n => hP (εs n) (hεn n).1
    exact affine_lower_seq hp hOo hOb hsub hD hR W hα hC3 ξ εs hεs P (fun n => (hPe n).1)
      (fun n => v (εs n)) (hv.comp hεs) (fun n => (hεn n).2.2) hEt (fun n => (hεn n).2.1)
  -- letting `E ↓ M`
  have hMt : M < ⊤ := lt_top_iff_ne_top.2 hM
  have hlim : Tendsto (fun k : ℕ => (C : ℝ≥0∞) ^ p.toReal * (M + (k : ℝ≥0∞)⁻¹)) atTop
      (𝓝 ((C : ℝ≥0∞) ^ p.toReal * (M + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero)
      (Or.inr (by simp))
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  refine key _ (ENNReal.lt_add_right hM (by simp)) (ENNReal.add_lt_top.2 ⟨hMt, ?_⟩)
  simpa using (show (0 : ℝ≥0∞) < k by exact_mod_cast hk)

/-- **Proposition 3.17 (a), lower bound** (deterministic form): if `{I_ε}` `Γ`-converges to
`u ↦ ∫_O W_lim(x,∇u)` with `W_lim(x,ξ)` independent of `x ∈ O`, then
`c|ξ|ᵖ ≤ W_lim(x,ξ)` with `c = α C^{-p}`. -/
theorem lower_bound_of_gammaConverges [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (Wlim : Sp N → Mat m N → ℝ≥0∞)
    (hΓ : GammaConvergesOe (intEnergy W Oe) (fun u : W1p N m p O => ∫⁻ x in O, Wlim x (u.grad x)))
    (hind : ∀ ξ, ∀ x ∈ O, ∀ y ∈ O, Wlim x ξ = Wlim y ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ, ∀ x ∈ O, ENNReal.ofReal c * ‖ξ‖ₑ ^ p.toReal ≤ Wlim x ξ := by
  obtain ⟨C, hC0, hlow⟩ := affine_lower hp hOo hOb hsub hD hC2 hR W hα hC3
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq0 : 0 < p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rw [ENNReal.toReal_one] at this; linarith
  have hCq : (0 : ℝ) < (C : ℝ) ^ p.toReal := Real.rpow_pos_of_pos (by exact_mod_cast hC0) _
  refine ⟨α / (C : ℝ) ^ p.toReal, div_pos hα hCq, fun ξ x hx => ?_⟩
  have hV0 : volume O ≠ 0 := (hOo.measure_pos volume ⟨x, hx⟩).ne'
  have hVt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  set u := W1p.affine (p := p) hOb (0 : Tgt m) ξ 0
  have hint : ∫⁻ y in O, Wlim y (u.grad y) = volume O * Wlim x ξ := by
    rw [mul_comm, ← setLIntegral_const]
    exact setLIntegral_congr_fun hOo.measurableSet fun y hy => hind ξ y hy x hx
  have h1 := (hlow ξ).trans (mul_le_mul_right ((hΓ u).2.trans hint.le) _)
  have h1' : ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal * volume O ≤
      (C : ℝ≥0∞) ^ p.toReal * Wlim x ξ * volume O := by
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h1 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h1'
  have hCt : ((C : ℝ≥0∞) ^ p.toReal) ≠ ⊤ := by simp [hq0.le]
  have hC0' : ((C : ℝ≥0∞) ^ p.toReal) ≠ 0 := by positivity
  rw [ENNReal.ofReal_div_of_pos hCq, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
    ENNReal.ofReal_coe_nnreal, ENNReal.div_eq_inv_mul, mul_assoc,
    ENNReal.inv_mul_le_iff hC0' hCt]
  calc ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ (C : ℝ≥0∞) ^ p.toReal * Wlim x ξ := by
        exact h1
    _ = _ := rfl

end StochHomog
