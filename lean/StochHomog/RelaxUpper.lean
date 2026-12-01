import StochHomog.RelaxDensity

/-!
# Relaxation of singular integrals: upper bound and conclusion

Last part of the proof of Theorem `Appendix-Singular-relax-Theorem` ([OAH-NC-JPM-2017,
Theorem 3.8]), formalized as `CitedSingularRelaxation` and now **proved**
(`citedSingularRelaxation`), for an arbitrary bounded open set `D` (no regularity of `D` is
needed) and `1 ≤ p < ∞`.

Upper bound: for `u ∈ W^{1,p}(D;ℝᵐ)`, take `vₖ` with locally constant gradient, `vₖ → u` in
`W^{1,p}` (`exists_locConstGrad_approx`), extract a subsequence with `∇vₖ → ∇u` a.e., so that
`∫_D 𝒵L(x,∇vₖ) → ∫_D 𝒵L(x,∇u)` (generalized dominated convergence, `𝒵L` being Carathéodory
with `p`-growth), and use the recovery functions `ψₖ` of `vₖ` (`exists_recovery`).
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- Convergence in `Lᵖ` implies convergence of `∫ |fₖ|ᵖ`. -/
theorem tendsto_lintegral_rpow_of_eLpNorm {E : Type*} [NormedAddCommGroup E] {μ : Measure (Sp N)}
    {q : ℝ} (hq : 1 ≤ q) {f : ℕ → Sp N → E} {g : Sp N → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) (ENNReal.ofReal q) μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ‖f k x‖ₑ ^ q ∂μ) atTop (𝓝 (∫⁻ x, ‖g x‖ₑ ^ q ∂μ)) := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hqt : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hN : ∀ φ : Sp N → E, ∫⁻ x, ‖φ x‖ₑ ^ q ∂μ = eLpNorm φ (ENNReal.ofReal q) μ ^ q := fun φ => by
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top, hqt,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
  simp_rw [hN]
  refine ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp ?_
  set Ng := eLpNorm g (ENNReal.ofReal q) μ
  have hNg : Ng ≠ ⊤ := hg.2.ne
  have hup : ∀ k, eLpNorm (f k) (ENNReal.ofReal q) μ ≤
      Ng + eLpNorm (f k - g) (ENNReal.ofReal q) μ := fun k => by
    calc eLpNorm (f k) (ENNReal.ofReal q) μ = eLpNorm (g + (f k - g)) (ENNReal.ofReal q) μ := by
          rw [add_sub_cancel]
      _ ≤ _ := eLpNorm_add_le hg.1 ((hf k).sub hg.1) hp1
  have hlow : ∀ k, Ng - eLpNorm (f k - g) (ENNReal.ofReal q) μ ≤
      eLpNorm (f k) (ENNReal.ofReal q) μ := fun k => by
    rw [tsub_le_iff_right]
    calc Ng = eLpNorm (f k + (g - f k)) (ENNReal.ofReal q) μ := by rw [add_sub_cancel]
      _ ≤ eLpNorm (f k) (ENNReal.ofReal q) μ + eLpNorm (g - f k) (ENNReal.ofReal q) μ :=
          eLpNorm_add_le (hf k) (hg.1.sub (hf k)) hp1
      _ = _ := by rw [eLpNorm_sub_comm]
  have h1 : Tendsto (fun k => Ng + eLpNorm (f k - g) (ENNReal.ofReal q) μ) atTop (𝓝 Ng) := by
    simpa using tendsto_const_nhds.add h
  have h2 : Tendsto (fun k => Ng - eLpNorm (f k - g) (ENNReal.ofReal q) μ) atTop (𝓝 Ng) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inl hNg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 hlow hup

/-- **Upper bound of the relaxation**: `lscEnv (v ↦ ∫_D L(x,∇v)) u ≤ ∫_D 𝒵L(x,∇u)`. -/
theorem lscEnv_le_lintegral_Zenv [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {D : Set (Sp N)} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    {L : Sp N → Mat m N → ℝ≥0∞} (hLm : Measurable (uncurry L)) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ L x ξ)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {lam : Sp N → ℝ} (hΛ : InClassLambda lam) (hR3 : LambdaContinuity L lam)
    (u : W1p N m p D) :
    lscEnv (fun v : W1p N m p D => ∫⁻ x in D, L x (v.grad x)) u ≤
      ∫⁻ x in D, Zenv L x (u.grad x) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨q, rfl⟩ : ∃ q : ℝ, p = ENNReal.ofReal q := ⟨p.toReal, (ENNReal.ofReal_toReal hp).symm⟩
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.1 hp1
  have hq0 : 0 < q := by linarith
  have hqt : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hR1q : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ q ≤ L x ξ := by simpa only [hqt] using hR1
  have hR2q : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ q) := by
    simpa only [hqt] using hR2
  have hDm : MeasurableSet D := hDo.measurableSet
  set ek : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hek
  have hekpos : ∀ k, 0 < ek k := fun k => by positivity
  have hek0 : Tendsto (fun k => ENNReal.ofReal (ek k)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h
    exact h
  have hekanti : Antitone ek := fun i j hij => by
    simp only [hek]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  -- approximation with locally constant gradient
  choose v hvLC hvf hvg using fun k => exists_locConstGrad_approx hDo hDb u (hekpos k)
  have hgradLp : Tendsto (fun k => eLpNorm ((v k).grad - u.grad) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hek0 (fun k => zero_le)
      fun k => hvg k
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hq0)
    (fun k => (v k).memLp_grad.1) u.memLp_grad.1 hgradLp).exists_seq_tendsto_ae
  set w : ℕ → W1p N m (ENNReal.ofReal q) D := fun k => v (ns k) with hw
  have hwle : ∀ k, ENNReal.ofReal (ek (ns k)) ≤ ENNReal.ofReal (ek k) := fun k =>
    ENNReal.ofReal_le_ofReal (hekanti (hns.id_le k))
  -- the recovery functions
  choose ψ hψf hψE using fun k => exists_recovery (q := q) hDo hDb hLm hα hR1q hR2q hΛ hR3
    (w k) (hvLC (ns k)) (hekpos k) (hekpos k)
  -- `ψₖ → u` in `Lᵖ(D)`
  have hψ : Tendsto ψ atTop (𝓝 u) := by
    rw [tendsto_iff_edist_tendsto_0]
    simp only [W1p.edist_def]
    have hb : ∀ k, eLpNorm ((ψ k).toFun - u.toFun) (ENNReal.ofReal q) (volume.restrict D) ≤
        ENNReal.ofReal (ek k) * volume D ^ q⁻¹ + ENNReal.ofReal (ek k) := fun k => by
      have h1 : eLpNorm ((ψ k).toFun - (w k).toFun) (ENNReal.ofReal q) (volume.restrict D) ≤
          ENNReal.ofReal (ek k) * volume D ^ q⁻¹ := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top, hqt]
        calc (∫⁻ x in D, ‖((ψ k).toFun - (w k).toFun) x‖ₑ ^ q) ^ (1 / q)
            ≤ (ENNReal.ofReal (ek k) ^ q * volume D) ^ (1 / q) :=
              ENNReal.rpow_le_rpow (hψf k) (by positivity)
          _ = ENNReal.ofReal (ek k) * volume D ^ q⁻¹ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hq0.ne', ENNReal.rpow_one, one_div]
      calc eLpNorm ((ψ k).toFun - u.toFun) (ENNReal.ofReal q) (volume.restrict D)
          = eLpNorm (((ψ k).toFun - (w k).toFun) + ((w k).toFun - u.toFun)) (ENNReal.ofReal q)
              (volume.restrict D) := by rw [sub_add_sub_cancel]
        _ ≤ _ := eLpNorm_add_le ((ψ k).memLp.1.sub (w k).memLp.1) ((w k).memLp.1.sub u.memLp.1)
            hp1
        _ ≤ _ := add_le_add h1 ((hvf (ns k)).trans (hwle k))
    have hlim : Tendsto (fun k => ENNReal.ofReal (ek k) * volume D ^ q⁻¹ +
        ENNReal.ofReal (ek k)) atTop (𝓝 0) := by
      have hV : volume D ^ q⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le) hDb.measure_lt_top.ne
      have h := (ENNReal.Tendsto.mul_const (b := volume D ^ q⁻¹) hek0 (Or.inr hV)).add hek0
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k => zero_le) hb
  -- `∫ 𝒵L(x,∇wₖ) → ∫ 𝒵L(x,∇u)`
  have hgw : Tendsto (fun k => eLpNorm ((w k).grad - u.grad) (ENNReal.ofReal q)
      (volume.restrict D)) atTop (𝓝 0) := hgradLp.comp hns.tendsto_atTop
  have hZ : Tendsto (fun k => ∫⁻ x in D, Zenv L x ((w k).grad x)) atTop
      (𝓝 (∫⁻ x in D, Zenv L x (u.grad x))) := by
    have hint := tendsto_lintegral_rpow_of_eLpNorm hq1 (fun k => (w k).memLp_grad.1)
      u.memLp_grad hgw
    have hgfin : ∫⁻ x in D, ‖u.grad x‖ₑ ^ q < ⊤ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by simpa using hq0 : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top u.memLp_grad.2
      rwa [hqt] at h
    have hmeasG : ∀ φ : W1p N m (ENNReal.ofReal q) D,
        AEMeasurable (fun x => ‖φ.grad x‖ₑ ^ q) (volume.restrict D) := fun φ =>
      φ.memLp_grad.1.enorm.pow_const _
    have hGint : ∀ φ : W1p N m (ENNReal.ofReal q) D,
        ∫⁻ x in D, ENNReal.ofReal β * (1 + ‖φ.grad x‖ₑ ^ q) =
          ENNReal.ofReal β * (volume D + ∫⁻ x in D, ‖φ.grad x‖ₑ ^ q) := fun φ => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        setLIntegral_const, one_mul]
    refine tendsto_lintegral_of_dominated_limsup
      (G := fun k x => ENNReal.ofReal β * (1 + ‖(w k).grad x‖ₑ ^ q))
      (g := fun x => ENNReal.ofReal β * (1 + ‖u.grad x‖ₑ ^ q))
      (fun k => aemeasurable_Zenv_comp hp1 ENNReal.ofReal_ne_top hLm hβ hR2 hΛ.1.1 hR3
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
        (w k).memLp_grad.1.aemeasurable)
      (fun k => (aemeasurable_const.add (hmeasG (w k))).const_mul _)
      (fun k => Eventually.of_forall fun x => hR2q x _) ?_ ?_ ?_ ?_
    · filter_upwards [hae] with x hx
      exact ((continuous_Zenv hp1 ENNReal.ofReal_ne_top hLm hβ hR2 x).tendsto _).comp hx
    · filter_upwards [hae] with x hx
      refine ENNReal.Tendsto.const_mul (tendsto_const_nhds.add ?_) (Or.inr ENNReal.ofReal_ne_top)
      exact ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hx)
    · refine le_of_eq ?_
      simp_rw [hGint]
      refine (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hint)
        (Or.inr ENNReal.ofReal_ne_top)).limsup_eq
    · rw [hGint]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨hDb.measure_lt_top, hgfin⟩)
  have hZfin : ∫⁻ x in D, Zenv L x (u.grad x) < ⊤ := by
    have hgfin : ∫⁻ x in D, ‖u.grad x‖ₑ ^ q < ⊤ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by simpa using hq0 : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top u.memLp_grad.2
      rwa [hqt] at h
    calc ∫⁻ x in D, Zenv L x (u.grad x) ≤ ∫⁻ x in D, ENNReal.ofReal β * (1 + ‖u.grad x‖ₑ ^ q) :=
          lintegral_mono fun x => hR2q x _
      _ = ENNReal.ofReal β * (volume D + ∫⁻ x in D, ‖u.grad x‖ₑ ^ q) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨hDb.measure_lt_top, hgfin⟩)
  -- conclusion
  set Z := ∫⁻ x in D, Zenv L x (u.grad x)
  set e : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (ek k)
  have hVt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hR : Tendsto (fun k => e k * volume D + (1 + e k) * (2 * e k * volume D +
      (1 + e k) * ∫⁻ x in D, Zenv L x ((w k).grad x))) atTop (𝓝 Z) := by
    have h1 : Tendsto (fun k => 1 + e k) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hek0
    have h2 : Tendsto (fun k => e k * volume D) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hek0 (Or.inr hVt)
    have h3 : Tendsto (fun k => 2 * e k * volume D) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul h2 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      simpa [mul_assoc] using this
    have h4 : Tendsto (fun k => (1 + e k) * ∫⁻ x in D, Zenv L x ((w k).grad x)) atTop
        (𝓝 (1 * Z)) := ENNReal.Tendsto.mul h1 (Or.inr hZfin.ne) hZ (Or.inr ENNReal.one_ne_top)
    have h5 := ENNReal.Tendsto.mul h1 (Or.inr (by simpa using hZfin.ne)) (h3.add h4)
      (Or.inr ENNReal.one_ne_top)
    simpa using h2.add h5
  calc lscEnv (fun v : W1p N m (ENNReal.ofReal q) D => ∫⁻ x in D, L x (v.grad x)) u
      ≤ liminf (fun k => ∫⁻ x in D, L x ((ψ k).grad x)) atTop := iInf₂_le ψ hψ
    _ ≤ liminf (fun k => e k * volume D + (1 + e k) * (2 * e k * volume D +
          (1 + e k) * ∫⁻ x in D, Zenv L x ((w k).grad x))) atTop :=
        liminf_le_liminf (Eventually.of_forall hψE)
    _ = Z := hR.liminf_eq

/-- **Relaxation of singular integrals** ([OAH-NC-JPM-2017, Theorem 3.8], Theorem
`Appendix-Singular-relax-Theorem` of the paper), proved for every bounded open set `D` and
`1 ≤ p < ∞`. -/
theorem citedSingularRelaxation [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    CitedSingularRelaxation N m p := by
  intro D hDo hDb L hLm α β hα hβ hR1 hR2 ⟨lam, hΛ, hR3⟩ u
  exact le_antisymm (lscEnv_le_lintegral_Zenv hp hDo hDb hLm hα hβ.le hR1 hR2 hΛ hR3 u)
    (lintegral_Zenv_le_lscEnv hp hDo hDb hLm hα hβ.le hR1 hR2 hΛ hR3 u)

end StochHomog
