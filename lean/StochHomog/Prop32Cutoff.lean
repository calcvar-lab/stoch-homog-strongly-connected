import StochHomog.LocalDirichlet

/-!
# Step 4 of the proof of Proposition 3.2: the cut-off method

For fixed `ε`, `ρ`, `λ`, with the cut-off `φ` between `Q_{λρ}(x₀)` and `Q_ρ(x₀)` and
`v = u + φ(u_{x₀} - u)`, every competitor `w` with `w - u_{x₀} ∈ W^{1,p}_0(Q_{λρ}(x₀))` gives the
competitor `v + (w - u_{x₀})` for `m^{ω,ε}_u(Q_ρ(x₀))`; this yields (`mloc_le_cutoff`)
`m^{ω,ε}_u(Q_ρ) ≤ m^{ω,ε}_{u_{x₀}}(Q_{λρ}) + ∫_{Q_ρ ∖ Q_{λρ}} β̂(1+|ξ₀|ᵖ)(1 + Kᵖρ^{-p}|u - u_{x₀}|ᵖ + |∇u|ᵖ)`,
the inequality preceding (4.43) (taking the infimum over `w` replaces the tolerance `η`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

theorem HasWeakGrad.neg_univ {f : Sp N → Tgt m} {g : Sp N → Mat m N} (h : HasWeakGrad univ f g) :
    HasWeakGrad univ (fun y => -f y) (fun y => -g y) := by
  intro ψ hψ hcs hts v
  have := h ψ hψ hcs hts v
  simp only [smul_neg, integral_neg, ContinuousLinearMap.neg_apply]
  rw [this]

theorem W1p0ae.neg {p : ℝ≥0∞} {A : Set (Sp N)} {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hφ : φ ∈ W1p0ae p A) : ((fun y => -φ.1 y), (fun y => -φ.2 y)) ∈ W1p0ae p A := by
  refine ⟨?_, hφ.2.1.neg, hφ.2.2.1.neg, HasWeakGrad.neg_univ hφ.2.2.2⟩
  filter_upwards [hφ.1] with y hy hyA
  simp [hy hyA]

theorem W1p0_subset_W1p0ae' {p : ℝ≥0∞} {A : Set (Sp N)} {φ : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (h : φ ∈ W1p0 p A) : φ ∈ W1p0ae p A := W1p0_subset_W1p0ae p A h

/-- **The cut-off inequality of Step 4** at fixed `ε`, `ρ`, `λ`. -/
theorem mloc_le_cutoff [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (u : W1p N m p O)
    (S : Set (Sp N)) {W : Sp N → Mat m N → ℝ≥0∞} {β : ℝ} (hβ : 0 ≤ β)
    (hC4 : ∀ x ξ, W x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {ρ : ℝ} (hρ : 0 < ρ) {x₀ : Sp N} (hQO : closedBall x₀ (ρ / 2) ⊆ O) (a : Tgt m)
    (ξ₀ : Mat m N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, ‖fderiv ℝ (cutoff ht ρ x₀) y‖ ≤ K / ρ) :
    mloc W S u (cube ρ x₀) ≤ mloc W S (W1p.affine (p := p) hOb a ξ₀ x₀) (cube (t * ρ) x₀) +
      ∫⁻ y in cube ρ x₀ \ cube (t * ρ) x₀, ENNReal.ofReal (betaTilde p.toReal β ξ₀) *
        (1 + ENNReal.ofReal (K ^ p.toReal) *
            (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
          ‖u.grad y‖ₑ ^ p.toReal) := by
  have hp1 : 1 ≤ p.toReal := one_le_toReal_of_fact hp
  set c := cutoff ht ρ x₀ with hc
  set B := ∫⁻ y in cube ρ x₀ \ cube (t * ρ) x₀, ENNReal.ofReal (betaTilde p.toReal β ξ₀) *
        (1 + ENNReal.ofReal (K ^ p.toReal) *
            (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
          ‖u.grad y‖ₑ ^ p.toReal)
  -- the competitor `φ(u - u_{x₀})` of the library, in `W^{1,p}_0(Q_ρ(x₀))`
  set χ₁ : Sp N → Tgt m := fun y => c y • (u.toFun y - affX a ξ₀ x₀ y)
  set χ₂ : Sp N → Mat m N := fun y => c y • (u.grad y - ξ₀) +
    (fderiv ℝ c y).smulRight (u.toFun y - affX a ξ₀ x₀ y)
  have hχ : (χ₁, χ₂) ∈ (W1p0ae p (cube ρ x₀) : Set ((Sp N → Tgt m) × (Sp N → Mat m N))) := by
    refine W1p0_subset_W1p0ae' ?_
    obtain ⟨q, rfl⟩ : ∃ q : ℝ, p = ENNReal.ofReal q := ⟨p.toReal, (ENNReal.ofReal_toReal hp).symm⟩
    exact cutoff_sub_affine_mem_W1p0 hOo hOb u a ξ₀ x₀ ht hρ x₀ hQO
  have htρ : t * ρ ≤ ρ := mul_le_of_le_one_left hρ.le ht.2.le
  -- `m_{u_{x₀}}(Q_{λρ}) + B = inf_w (∫_{Q_{λρ}} W(ξ₀ + ∇(w - u_{x₀}))𝟙_S + B)`
  unfold mloc
  rw [ENNReal.iInf_add]
  refine le_iInf fun ψ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hψ => ?_
  -- the competitor `v + (w - u_{x₀}) - u = -φ(u - u_{x₀}) + (w - u_{x₀})`
  have hφ := W1p0ae.add (le_refl _) (cube_mono htρ x₀) (W1p0ae.neg hχ) hψ
  refine (iInf₂_le _ hφ).trans ?_
  simp only
  have hsplit : cube ρ x₀ = cube (t * ρ) x₀ ∪ (cube ρ x₀ \ cube (t * ρ) x₀) :=
    (union_diff_cancel (cube_mono htρ x₀)).symm
  rw [hsplit, lintegral_union ((isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet)
    disjoint_sdiff_right]
  refine add_le_add (le_of_eq ?_) ?_
  · -- on `Q_{λρ}`, `∇(u + φ) = ξ₀ + ∇(w - u_{x₀})`
    refine setLIntegral_congr_fun (isOpen_cube _ _).measurableSet fun y hy => ?_
    have h1 : c y = 1 := cutoff_eq_one ht hρ x₀ hy
    have h0 : fderiv ℝ c y = 0 := fderiv_cutoff_eq_zero ht hρ x₀ hy
    have : u.grad y + ((fun y => -χ₂ y) + ψ.2) y =
        (W1p.affine (p := p) (O := O) hOb a ξ₀ x₀).grad y + ψ.2 y := by
      show u.grad y + (-(c y • (u.grad y - ξ₀) +
        (fderiv ℝ c y).smulRight (u.toFun y - affX a ξ₀ x₀ y)) + ψ.2 y) = ξ₀ + ψ.2 y
      rw [h1, h0, one_smul, ContinuousLinearMap.zero_smulRight, add_zero]
      abel
    by_cases hyS : y ∈ S
    · rw [indicator_of_mem hyS, indicator_of_mem hyS]
      exact congrArg (W y) this
    · rw [indicator_of_notMem hyS, indicator_of_notMem hyS]
  · -- on `Q_ρ ∖ Q_{λρ}`, `∇(w - u_{x₀}) = 0` a.e. and the growth bound
    have hUo : IsOpen (closure (cube (t * ρ) x₀))ᶜ := isClosed_closure.isOpen_compl
    have hψ0 := W1p0ae.grad_ae_zero hUo (disjoint_compl_left.mono_right subset_closure) hψ
    have hsph : volume (sphere x₀ (t * ρ / 2)) = 0 := Measure.addHaar_sphere volume x₀ _
    have htρ0 : 0 < t * ρ := mul_pos ht.1 hρ
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' ((isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet)]
    have hns : ∀ᵐ y ∂volume, y ∉ sphere x₀ (t * ρ / 2) := measure_eq_zero_iff_ae_notMem.1 hsph
    rw [EventuallyEq, ae_restrict_iff' hUo.measurableSet] at hψ0
    filter_upwards [hns, hψ0] with y hys hyψ hy
    have hyU : y ∈ (closure (cube (t * ρ) x₀))ᶜ := by
      intro hcl
      rw [cube_eq_ball htρ0, closure_ball _ (by positivity)] at hcl
      rcases (le_iff_lt_or_eq.1 (mem_closedBall.1 hcl)) with hlt | heq
      · exact hy.2 (by rw [cube_eq_ball htρ0]; exact hlt)
      · exact hys heq
    have hψy : ψ.2 y = 0 := hyψ hyU
    have hneg : (-fderiv ℝ c y).smulRight (u.toFun y - affX a ξ₀ x₀ y) =
        -((fderiv ℝ c y).smulRight (u.toFun y - affX a ξ₀ x₀ y)) := by
      ext v; simp
    have heq : u.grad y + ((fun y => -χ₂ y) + ψ.2) y =
        ξ₀ + ((1 - c y) • (u.grad y - ξ₀) +
          (-fderiv ℝ c y).smulRight (u.toFun y - affX a ξ₀ x₀ y)) := by
      show u.grad y + (-(c y • (u.grad y - ξ₀) +
        (fderiv ℝ c y).smulRight (u.toFun y - affX a ξ₀ x₀ y)) + ψ.2 y) = _
      rw [hψy, add_zero, hneg]
      module
    refine (indicator_le_self _ _ y).trans ?_
    show W y (u.grad y + ((fun y => -χ₂ y) + ψ.2) y) ≤ _
    rw [heq]
    refine (hC4 y _).trans ?_
    refine enorm_rpow_bound hp1 hβ ξ₀ (u.grad y) (1 - c y)
      (by linarith [cutoff_le_one ht ρ x₀ y]) (by linarith [cutoff_nonneg ht ρ x₀ y])
      (-fderiv ℝ c y) _ hK0 hρ ?_
    rw [norm_neg]; exact hK y

theorem tendsto_mul_nhdsGT {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ρ : ℝ => t * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun ρ : ℝ => t * ρ) (𝓝 0) (𝓝 (t * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact mul_pos ht hρ

/-- `|Q_ρ|⁻¹ = λᴺ |Q_{λρ}|⁻¹`. -/
theorem inv_volume_cube_eq {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (x : Sp N) [NeZero N] :
    (volume (cube ρ x))⁻¹ = ENNReal.ofReal (t ^ N) * (volume (cube (t * ρ) x))⁻¹ := by
  have hc0 : ENNReal.ofReal (t ^ N) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hct : ENNReal.ofReal (t ^ N) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV : volume (cube (t * ρ) x) = ENNReal.ofReal (t ^ N) * volume (cube ρ x) := by
    rw [volume_cube, volume_cube, ENNReal.ofReal_mul ht.le, mul_pow, ENNReal.ofReal_pow ht.le]
  rw [hV, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 hct, one_mul]

/-- **Step 4 of the proof of Proposition 3.2** (the cut-off method), eq. (4.38), at a point `x₀`
where `ρ^{-p}⨍_{Q_ρ(x₀)}|u - u_{x₀}|ᵖ → 0` and `⨍_{Q_ρ(x₀)}|∇u|ᵖ → |∇u(x₀)|ᵖ`, combined with
Remark 4.2:
`limsup_{ρ→0} m̄^ω_u(Q_ρ(x₀))/|Q_ρ(x₀)| ≤ limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[W_ε;O_ε](x₀,∇u(x₀))`. -/
theorem limsup_mbar_ratio_le [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (Oe : ℝ → Set (Sp N)) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {β : ℝ} (hβ : 0 ≤ β)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (u : W1p N m p O) {x₀ : Sp N} (hx₀ : x₀ ∈ O) {a : Tgt m}
    (hE : Tendsto (fun ρ => (volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀,
      ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a (u.grad x₀) x₀ y‖ₑ ^ p.toReal)
      (𝓝[>] 0) (𝓝 0))
    (hLeb : Tendsto (fun ρ => (∫⁻ y in cube ρ x₀, ‖u.grad y‖ₑ ^ p.toReal) / volume (cube ρ x₀))
      (𝓝[>] 0) (𝓝 (‖u.grad x₀‖ₑ ^ p.toReal))) :
    limsup (fun ρ => mbar W Oe u (cube ρ x₀) / volume (cube ρ x₀)) (𝓝[>] 0) ≤
      HupperLim p W Oe x₀ (u.grad x₀) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ, ξ = u.grad x₀ := ⟨_, rfl⟩
  rw [← hξ₀] at hE hLeb ⊢
  obtain ⟨G, hGd⟩ : ∃ G, G = ‖ξ₀‖ₑ ^ p.toReal := ⟨_, rfl⟩
  rw [← hGd] at hLeb
  have hGt : G ≠ ⊤ := by rw [hGd]; exact ENNReal.rpow_ne_top_of_nonneg hpr.le enorm_ne_top
  obtain ⟨bt, hbt⟩ : ∃ c, c = ENNReal.ofReal (betaTilde p.toReal β ξ₀) := ⟨_, rfl⟩
  have hbtt : bt ≠ ⊤ := by rw [hbt]; exact ENNReal.ofReal_ne_top
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hOo x₀ hx₀
  have hevρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀
  have hfint : ∫⁻ y in O, ‖u.grad y‖ₑ ^ p.toReal < ⊤ := by
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp]
    exact ENNReal.rpow_lt_top_of_nonneg hpr.le u.memLp_grad.2.ne
  -- for fixed `λ = t`
  have key : ∀ t ∈ Ioo (0 : ℝ) 1,
      limsup (fun ρ => mbar W Oe u (cube ρ x₀) / volume (cube ρ x₀)) (𝓝[>] 0) ≤
        HupperLim p W Oe x₀ ξ₀ + bt * (ENNReal.ofReal (1 - t ^ N) * (1 + G)) := by
    intro t ht
    obtain ⟨K, hK0, hK⟩ := exists_cutoff_fderiv_bound (N := N) ht
    obtain ⟨τ, hτ⟩ : ∃ c, c = ENNReal.ofReal (1 - t ^ N) := ⟨_, rfl⟩
    obtain ⟨Hs, hHsd⟩ : ∃ H : ℝ → ℝ≥0∞,
        H = fun r => limsup (fun ε => Hrho p (W ε) (Oe ε) r x₀ ξ₀) (𝓝[>] 0) := ⟨_, rfl⟩
    obtain ⟨E, hEd⟩ : ∃ E : ℝ → ℝ≥0∞, E = fun ρ => (volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀,
        ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal := ⟨_, rfl⟩
    obtain ⟨A, hAd⟩ : ∃ A : ℝ → ℝ≥0∞,
        A = fun r => (∫⁻ y in cube r x₀, ‖u.grad y‖ₑ ^ p.toReal) / volume (cube r x₀) := ⟨_, rfl⟩
    obtain ⟨b, hbd⟩ : ∃ b : ℝ → ℝ≥0∞, b = fun ρ => (volume (cube ρ x₀))⁻¹ *
        ∫⁻ y in cube ρ x₀ \ cube (t * ρ) x₀, ‖u.grad y‖ₑ ^ p.toReal := ⟨_, rfl⟩
    rw [← hEd] at hE
    rw [← hAd] at hLeb
    -- the bound for every small `ρ`
    have hρ : ∀ ρ ∈ Ioo (0 : ℝ) δ₀, mbar W Oe u (cube ρ x₀) / volume (cube ρ x₀) ≤
        Hs (t * ρ) + bt * (τ + ENNReal.ofReal (K ^ p.toReal) * E ρ + b ρ) := by
      rintro ρ ⟨hρ0, hρδ⟩
      have hQO : closedBall x₀ (ρ / 2) ⊆ O := (closedBall_subset_ball (by linarith)).trans hball
      have hcubeO : cube ρ x₀ ⊆ O := fun y hy => hQO (by
        rw [cube_eq_ball hρ0] at hy; exact ball_subset_closedBall hy)
      have htρ0 : 0 < t * ρ := mul_pos ht.1 hρ0
      have hKρ : ∀ y, ‖fderiv ℝ (cutoff ht ρ x₀) y‖ ≤ K / ρ := fun y => hK ρ x₀ y hρ0
      set D := cube ρ x₀ \ cube (t * ρ) x₀ with hD
      have hDm : MeasurableSet D :=
        (isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet
      have hDO : D ⊆ O := diff_subset.trans hcubeO
      set B := ∫⁻ y in D, ENNReal.ofReal (betaTilde p.toReal β ξ₀) *
        (1 + ENNReal.ofReal (K ^ p.toReal) *
            (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
          ‖u.grad y‖ₑ ^ p.toReal) with hB
      -- `m̄_u(Q_ρ) ≤ m̄_{u_{x₀}}(Q_{λρ}) + B`
      have hmbar : mbar W Oe u (cube ρ x₀) ≤
          mbar W Oe (W1p.affine (p := p) hOb a ξ₀ x₀) (cube (t * ρ) x₀) + B := by
        refine (limsup_le_limsup (Eventually.of_forall fun ε =>
          mloc_le_cutoff hp hOo hOb u (Oe ε) hβ (hC4 ε) hρ0 hQO a ξ₀ ht hK0 hKρ)
          (by isBoundedDefault) (by isBoundedDefault)).trans ?_
        refine (ennreal_limsup_add_le _ _).trans (add_le_add le_rfl ?_)
        exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)
      -- the affine part: Remark 4.2
      have haff : (volume (cube (t * ρ) x₀))⁻¹ *
          mbar W Oe (W1p.affine (p := p) hOb a ξ₀ x₀) (cube (t * ρ) x₀) = Hs (t * ρ) := by
        have hVi : (volume (cube (t * ρ) x₀))⁻¹ ≠ ⊤ :=
          ENNReal.inv_ne_top.2 (volume_cube_pos htρ0 x₀).ne'
        rw [mbar, ← ENNReal.limsup_const_mul_of_ne_top hVi, hHsd]
        simp_rw [mloc_affine_div hOb _ _ a ξ₀ x₀ htρ0]
      -- the remainder
      have hmeasE : AEMeasurable (fun y => ENNReal.ofReal (K ^ p.toReal) *
          (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal))
          (volume.restrict D) := by
        have h1 : AEStronglyMeasurable (fun y => u.toFun y - affX a ξ₀ x₀ y)
            (volume.restrict D) :=
          (u.memLp.1.mono_measure (Measure.restrict_mono hDO le_rfl)).sub
            (lipschitzWith_affineMap a ξ₀ x₀).continuous.aestronglyMeasurable
        exact (h1.enorm.pow_const _).const_mul _ |>.const_mul _
      have hm1 : AEMeasurable (fun y => (1 : ℝ≥0∞) + ENNReal.ofReal (K ^ p.toReal) *
          (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal))
          (volume.restrict D) := aemeasurable_const.add hmeasE
      have hBeq : B = bt * (volume D + ENNReal.ofReal (K ^ p.toReal) *
          (∫⁻ y in D, ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
          ∫⁻ y in D, ‖u.grad y‖ₑ ^ p.toReal) := by
        rw [hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hbt,
          lintegral_add_left' hm1, lintegral_add_left' aemeasurable_const, setLIntegral_const,
          one_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hvolD : volume D = volume (cube ρ x₀) * τ := by
        rw [hD, hτ, SubaddCube.volume_cube_diff hρ0 htρ0.le (mul_le_of_le_one_left hρ0.le ht.2.le),
          mul_div_cancel_right₀ _ hρ0.ne']
      have hV0 : volume (cube ρ x₀) ≠ 0 := (volume_cube_pos hρ0 x₀).ne'
      have hVt : volume (cube ρ x₀) ≠ ⊤ := volume_cube_ne_top ρ x₀
      have hVVt : volume (cube (t * ρ) x₀) ≤ volume (cube ρ x₀) :=
        measure_mono (cube_mono (mul_le_of_le_one_left hρ0.le ht.2.le) x₀)
      calc mbar W Oe u (cube ρ x₀) / volume (cube ρ x₀)
          = (volume (cube ρ x₀))⁻¹ * mbar W Oe u (cube ρ x₀) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ (volume (cube ρ x₀))⁻¹ *
              (mbar W Oe (W1p.affine (p := p) hOb a ξ₀ x₀) (cube (t * ρ) x₀) + B) :=
            mul_le_mul_of_nonneg_left hmbar (by positivity)
        _ = (volume (cube ρ x₀))⁻¹ *
              mbar W Oe (W1p.affine (p := p) hOb a ξ₀ x₀) (cube (t * ρ) x₀) +
            (volume (cube ρ x₀))⁻¹ * B := mul_add _ _ _
        _ ≤ (volume (cube (t * ρ) x₀))⁻¹ *
              mbar W Oe (W1p.affine (p := p) hOb a ξ₀ x₀) (cube (t * ρ) x₀) +
            bt * (τ + ENNReal.ofReal (K ^ p.toReal) * E ρ + b ρ) := by
            refine add_le_add (mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.2 hVVt)
              (by positivity)) ?_
            rw [hBeq, hvolD, hEd, hbd]
            calc (volume (cube ρ x₀))⁻¹ * (bt * (volume (cube ρ x₀) * τ +
                  ENNReal.ofReal (K ^ p.toReal) * (∫⁻ y in D, ENNReal.ofReal (ρ⁻¹ ^ p.toReal) *
                    ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
                  ∫⁻ y in D, ‖u.grad y‖ₑ ^ p.toReal))
                = bt * ((volume (cube ρ x₀))⁻¹ * volume (cube ρ x₀) * τ +
                    ENNReal.ofReal (K ^ p.toReal) * ((volume (cube ρ x₀))⁻¹ *
                      ∫⁻ y in D, ENNReal.ofReal (ρ⁻¹ ^ p.toReal) *
                        ‖u.toFun y - affX a ξ₀ x₀ y‖ₑ ^ p.toReal) +
                    (volume (cube ρ x₀))⁻¹ * ∫⁻ y in D, ‖u.grad y‖ₑ ^ p.toReal) := by ring
              _ ≤ _ := by
                rw [ENNReal.inv_mul_cancel hV0 hVt, one_mul]
                gcongr
                exact mul_le_mul_of_nonneg_left (lintegral_mono_set sdiff_subset) (by positivity)
        _ = Hs (t * ρ) + bt * (τ + ENNReal.ofReal (K ^ p.toReal) * E ρ + b ρ) := by rw [haff]
    -- `b(ρ) → (1 - λᴺ)|∇u(x₀)|ᵖ`
    have hb : Tendsto b (𝓝[>] 0) (𝓝 (G - ENNReal.ofReal (t ^ N) * G)) := by
      have h2 : Tendsto (fun ρ => ENNReal.ofReal (t ^ N) * A (t * ρ)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (t ^ N) * G)) :=
        ENNReal.Tendsto.const_mul (hLeb.comp (tendsto_mul_nhdsGT ht.1))
          (Or.inr ENNReal.ofReal_ne_top)
      refine (ENNReal.Tendsto.sub hLeb h2 (Or.inl hGt)).congr' ?_
      filter_upwards [hevρ] with ρ hρ
      obtain ⟨hρ0, hρδ⟩ := hρ
      have htρ0 : 0 < t * ρ := mul_pos ht.1 hρ0
      have hcubeO : cube ρ x₀ ⊆ O := fun y hy =>
        hball (by rw [cube_eq_ball hρ0] at hy; exact ball_subset_ball (by linarith) hy)
      have hfin : ∫⁻ y in cube (t * ρ) x₀, ‖u.grad y‖ₑ ^ p.toReal ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set ((cube_mono
          (mul_le_of_le_one_left hρ0.le ht.2.le) x₀).trans hcubeO)) hfint).ne
      have hsplit : (∫⁻ y in cube ρ x₀ \ cube (t * ρ) x₀, ‖u.grad y‖ₑ ^ p.toReal) +
          ∫⁻ y in cube (t * ρ) x₀, ‖u.grad y‖ₑ ^ p.toReal =
          ∫⁻ y in cube ρ x₀, ‖u.grad y‖ₑ ^ p.toReal := by
        rw [← lintegral_union (isOpen_cube _ _).measurableSet disjoint_sdiff_left,
          sdiff_union_of_subset (cube_mono (mul_le_of_le_one_left hρ0.le ht.2.le) x₀)]
      have hVi : (volume (cube ρ x₀))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (volume_cube_pos hρ0 x₀).ne'
      show A ρ - ENNReal.ofReal (t ^ N) * A (t * ρ) = b ρ
      rw [hAd, hbd]
      simp only
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm (ENNReal.ofReal (t ^ N)),
        mul_assoc, ← inv_volume_cube_eq ht.1 hρ0, ← hsplit, mul_comm, mul_comm _ (_⁻¹),
        mul_add]
      exact ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hVi hfin)
    have hGeq : G - ENNReal.ofReal (t ^ N) * G = τ * G := by
      rw [hτ, ENNReal.ofReal_sub _ (pow_nonneg ht.1.le N), ENNReal.ofReal_one,
        ENNReal.sub_mul (fun _ _ => hGt), one_mul]
    rw [hGeq] at hb
    -- the passage to the limit `ρ → 0`
    have hHs : limsup (fun ρ => Hs (t * ρ)) (𝓝[>] 0) ≤ HupperLim p W Oe x₀ ξ₀ := by
      rw [HupperLim, ← hHsd]
      exact (tendsto_mul_nhdsGT ht.1).limsup_comp_le_limsup (u := Hs)
        (by isBoundedDefault) (by isBoundedDefault)
    have hbtc : bt * ENNReal.ofReal (K ^ p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top hbtt ENNReal.ofReal_ne_top
    calc limsup (fun ρ => mbar W Oe u (cube ρ x₀) / volume (cube ρ x₀)) (𝓝[>] 0)
        ≤ limsup (fun ρ => 1 * Hs (t * ρ) + (bt * ENNReal.ofReal (K ^ p.toReal) * E ρ +
            bt * b ρ) + bt * τ) (𝓝[>] 0) := by
          refine limsup_le_limsup (hevρ.mono fun ρ hρ' => (hρ ρ hρ').trans (le_of_eq ?_))
            (by isBoundedDefault) (by isBoundedDefault)
          ring
      _ ≤ 1 * limsup (fun ρ => Hs (t * ρ)) (𝓝[>] 0) +
            limsup (fun ρ => bt * ENNReal.ofReal (K ^ p.toReal) * E ρ + bt * b ρ) (𝓝[>] 0) +
            bt * τ := ennreal_limsup_affine_le _ _ ENNReal.one_ne_top _
      _ = 1 * limsup (fun ρ => Hs (t * ρ)) (𝓝[>] 0) + (bt * ENNReal.ofReal (K ^ p.toReal) * 0 +
            bt * (τ * G)) + bt * τ := by
          congr 2
          exact ((ENNReal.Tendsto.const_mul hE (Or.inr hbtc)).add
            (ENNReal.Tendsto.const_mul hb (Or.inr hbtt))).limsup_eq
      _ ≤ HupperLim p W Oe x₀ ξ₀ + bt * (τ * (1 + G)) := by
          rw [one_mul, mul_zero, zero_add]
          calc limsup (fun ρ => Hs (t * ρ)) (𝓝[>] 0) + bt * (τ * G) + bt * τ
              = limsup (fun ρ => Hs (t * ρ)) (𝓝[>] 0) + bt * (τ * (1 + G)) := by ring
            _ ≤ _ := by gcongr
      _ = _ := by rw [hτ]
  -- `λ → 1`
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ0 : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.2 hδ
  have htlim : Tendsto (fun t : ℝ => bt * (ENNReal.ofReal (1 - t ^ N) * (1 + G))) (𝓝[<] 1)
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (1 - t ^ N)) (𝓝 1)
        (𝓝 (ENNReal.ofReal (1 - 1 ^ N))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_pow N))).tendsto 1
    rw [one_pow, sub_self, ENNReal.ofReal_zero] at h1
    have h2 := ENNReal.Tendsto.mul_const (b := 1 + G)
      (h1.mono_left (nhdsWithin_le_nhds (s := Iio 1))) (Or.inr (ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, hGt⟩))
    rw [zero_mul] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := bt) h2 (Or.inr hbtt)
    rwa [mul_zero] at h3
  obtain ⟨t, htδ, ht⟩ := ((htlim.eventually (gt_mem_nhds hδ0)).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact (key t ht).trans (add_le_add le_rfl htδ.le)

end StochHomog
