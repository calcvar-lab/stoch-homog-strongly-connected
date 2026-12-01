import StochHomog.CitedZLipschitz
import StochHomog.SecondTheorem
import Homogenization.SmoothApproxW1p0
import Homogenization.PwAffineInterp

/-!
# Properties of `𝒵L` under (R₂): continuity and quasiconvexity in `W^{1,p}_0`

First part of the proof of Theorem `Appendix-Singular-relax-Theorem` (`CitedSingularRelaxation`).
Under (R₂) (`𝒵L(x,·)` has `p`-growth), `𝒵L(x,·)` is continuous (`continuous_Zenv`, from the
Lipschitz estimate `citedZLipschitz`) and quasiconvex for test functions in `W^{1,p}_0` of cubes
(`Zenv_mul_le_W1p0`): Theorem A.4 (`DacorognaTheorem-bis`), proved by
`𝒵_aff 𝒵L = 𝒵L` (`Zaff_ZU_eq`) and domain independence (`Zaff_le_normalized_Yt`) for `Aff₀`
test functions, the piecewise affine approximation of `C¹` functions
(`exists_Aff0_approx_of_contDiff`) and the smooth approximation in `W^{1,p}_0` with convergence of
the convex energies `β(1 + |ξ + ·|ᵖ)` (`exists_smooth_approx_W1p0`), with a reverse Fatou
argument.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Two convexity lemmas (copied from `Homogenization/Examples/ProperDomain.lean` of the
library `homogenization-beyond-convex-growth`, Apache 2.0, to avoid building the examples) -/

theorem norm_rpow_convexOn' (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun χ : Mat m N => ‖χ‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro χ _ ζ _ a b ha hb hab
  have hpow := (convexOn_rpow hp).2 (norm_nonneg χ) (norm_nonneg ζ) ha hb hab
  have hnorm : ‖a • χ + b • ζ‖ ≤ a * ‖χ‖ + b * ‖ζ‖ := by
    calc
      ‖a • χ + b • ζ‖ ≤ ‖a • χ‖ + ‖b • ζ‖ := norm_add_le _ _
      _ = a * ‖χ‖ + b * ‖ζ‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmono := Real.monotoneOn_rpow_Ici_of_exponent_nonneg (le_trans (by positivity) hp)
  have hpow' : (a * ‖χ‖ + b * ‖ζ‖) ^ p ≤ a * ‖χ‖ ^ p + b * ‖ζ‖ ^ p := by
    simpa [smul_eq_mul] using hpow
  have hmono' : ‖a • χ + b • ζ‖ ^ p ≤ (a * ‖χ‖ + b * ‖ζ‖) ^ p := by
    exact hmono (a := ‖a • χ + b • ζ‖) (b := a * ‖χ‖ + b * ‖ζ‖)
      (by simp) (by simp; positivity) hnorm
  simpa [smul_eq_mul] using hmono'.trans hpow'

theorem convexENN_of_nonneg_convexOn' {f : Mat m N → ℝ}
    (hf : ∀ χ, 0 ≤ f χ) (hconv : ConvexOn ℝ Set.univ f) :
    ConvexENN (fun χ => ENNReal.ofReal (f χ)) := by
  intro χ ζ t ht
  have ha : 0 ≤ (t : ℝ) := by exact_mod_cast t.2
  have hb : 0 ≤ ((1 - t : ℝ≥0) : ℝ) := by
    exact_mod_cast (show 0 ≤ (1 - t : ℝ≥0) from (1 - t).property)
  have hab : (t : ℝ) + ((1 - t : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_sub ht]
    simp
  have h := hconv.2 (Set.mem_univ χ) (Set.mem_univ ζ) ha hb hab
  have h₁ : 0 ≤ (t : ℝ) * f χ := mul_nonneg (by exact_mod_cast t.2) (hf χ)
  have h₂ : 0 ≤ ((1 - t : ℝ≥0) : ℝ) * f ζ :=
    mul_nonneg (by exact_mod_cast (show 0 ≤ (1 - t : ℝ≥0) from (1 - t).property)) (hf ζ)
  calc
    ENNReal.ofReal (f ((t : ℝ) • χ + ((1 - t : ℝ≥0) : ℝ) • ζ))
        ≤ ENNReal.ofReal ((t : ℝ) * f χ + ((1 - t : ℝ≥0) : ℝ) * f ζ) :=
          ENNReal.ofReal_le_ofReal h
    _ = (t : ℝ≥0∞) * ENNReal.ofReal (f χ) + (1 - t : ℝ≥0∞) * ENNReal.ofReal (f ζ) := by
      rw [ENNReal.ofReal_add h₁ h₂, ENNReal.ofReal_mul (by exact_mod_cast t.2),
        ENNReal.ofReal_mul (by exact_mod_cast (show 0 ≤ (1 - t : ℝ≥0) from (1 - t).property))]
      simp [ENNReal.ofReal_coe_nnreal]

section R2

variable {p : ℝ≥0∞} {L : Sp N → Mat m N → ℝ≥0∞} {β : ℝ}

theorem growth_ne_top (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (ξ : Mat m N) :
    ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ q) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg hq enorm_ne_top⟩)

theorem growth_ne_top' (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (R : ℝ) :
    ENNReal.ofReal β * (1 + ENNReal.ofReal R ^ q) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top⟩)

theorem Zenv_ne_top_of_growth
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (x : Sp N)
    (ξ : Mat m N) : Zenv L x ξ ≠ ⊤ :=
  ne_top_of_le_ne_top (growth_ne_top β ENNReal.toReal_nonneg ξ) (hR2 x ξ)

/-- Under (R₂), `𝒵L(x,·)` is continuous (from the Lipschitz estimate on `𝒵L`). -/
theorem continuous_Zenv (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hLm : Measurable (uncurry L)) (hβ : 0 ≤ β)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (x : Sp N) :
    Continuous (Zenv L x) := by
  obtain ⟨K, hK0, hK⟩ := citedZLipschitz (N := N) (m := m) hp1 hp β hβ
  have hfin := Zenv_ne_top_of_growth hR2 x
  set g : Mat m N → ℝ := fun ξ => (Zenv L x ξ).toReal
  have hg : ∀ ξ ζ, |g ξ - g ζ| ≤ K * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)) := by
    intro ξ ζ
    have h1 := hK L hLm hR2 x ξ ζ
    have h2 := hK L hLm hR2 x ζ ξ
    have hpos : 0 ≤ K * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)) := by positivity
    have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin ζ, ENNReal.ofReal_ne_top⟩) h1
    have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin ξ, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add (hfin ζ) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpos] at h1'
    rw [ENNReal.toReal_add (hfin ξ) ENNReal.ofReal_ne_top, norm_sub_rev ζ ξ,
      ENNReal.toReal_ofReal (by rw [norm_sub_rev] at hpos ⊢; linarith [hpos])] at h2'
    rw [abs_le]
    constructor
    · have : K * ‖ξ - ζ‖ * (1 + ‖ζ‖ ^ (p.toReal - 1) + ‖ξ‖ ^ (p.toReal - 1)) =
          K * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)) := by ring
      simp only [g]; linarith
    · simp only [g]; linarith
  have hgc : Continuous g := by
    rw [Metric.continuous_iff]
    intro ξ ε hε
    set M := K * (2 + ‖ξ‖ ^ (p.toReal - 1) + (‖ξ‖ + 1) ^ (p.toReal - 1)) + 1
    have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / M), by positivity, fun ζ hζ => ?_⟩
    rw [Real.dist_eq]
    have hζ1 : ‖ζ - ξ‖ < 1 := lt_of_lt_of_le (by rwa [dist_eq_norm] at hζ) (min_le_left _ _)
    have hζ2 : ‖ζ - ξ‖ < ε / M := lt_of_lt_of_le (by rwa [dist_eq_norm] at hζ) (min_le_right _ _)
    have hnζ : ‖ζ‖ ≤ ‖ξ‖ + 1 := by
      have := norm_le_insert' ζ ξ; linarith
    have hq : 0 ≤ p.toReal - 1 := by
      have := ENNReal.toReal_mono hp hp1; rw [ENNReal.toReal_one] at this; linarith
    have hpow : ‖ζ‖ ^ (p.toReal - 1) ≤ (‖ξ‖ + 1) ^ (p.toReal - 1) :=
      Real.rpow_le_rpow (norm_nonneg _) hnζ hq
    calc |g ζ - g ξ| ≤ K * ‖ζ - ξ‖ * (1 + ‖ζ‖ ^ (p.toReal - 1) + ‖ξ‖ ^ (p.toReal - 1)) := hg ζ ξ
      _ ≤ ‖ζ - ξ‖ * M := by
          have : K * (1 + ‖ζ‖ ^ (p.toReal - 1) + ‖ξ‖ ^ (p.toReal - 1)) ≤ M := by
            simp only [M]; nlinarith [norm_nonneg ζ]
          nlinarith [norm_nonneg (ζ - ξ)]
      _ < ε / M * M := by gcongr
      _ = ε := div_mul_cancel₀ _ hM.ne'
  have heq : Zenv L x = fun ξ => ENNReal.ofReal (g ξ) := funext fun ξ =>
    (ENNReal.ofReal_toReal (hfin ξ)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp hgc

/-- `𝒵_aff 𝒵L = 𝒵L`: the inequality on every domain with null boundary for `Aff₀` test
functions (`FonsecaProperties`(d)). -/
theorem Zenv_mul_le_Aff0 (x : Sp N) {D : Set (Sp N)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDne : D.Nonempty) (hDf : volume (frontier D) = 0) (ξ : Mat m N) {ψ : Sp N → Tgt m}
    (hψ : ψ ∈ (Aff0 D : Set (Sp N → Tgt m))) :
    Zenv L x ξ * volume D ≤ ∫⁻ y in D, Zenv L x (ξ + fderiv ℝ ψ y) := by
  have hZ : Zenv L x = ZU (L x) (cube 1 0) := funext (Zenv_eq_ZU L x)
  have hfix : Zaff (Zenv L x) = Zenv L x := by rw [hZ, Zaff_ZU_eq]
  have h1 := Zaff_le_normalized_Yt (Zenv L x) hD hDb hDne hDf ξ
  rw [hfix] at h1
  have h2 : Yt (fun _ => Zenv L x) D ξ ≤ ∫⁻ y in D, Zenv L x (ξ + fderiv ℝ ψ y) := iInf₂_le ψ hψ
  have hD0 : volume D ≠ 0 := (volume_pos_of_isOpen_nonempty hD hDne).ne'
  have hDt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  calc Zenv L x ξ * volume D ≤ (volume D)⁻¹ * Yt (fun _ => Zenv L x) D ξ * volume D := by gcongr
    _ = Yt (fun _ => Zenv L x) D ξ := by
        rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hD0 hDt, one_mul]
    _ ≤ _ := h2

theorem enorm_rpow_le_of_norm_le {ξ : Mat m N} {R : ℝ} (h : ‖ξ‖ ≤ R) {q : ℝ} (hq : 0 ≤ q) :
    ‖ξ‖ₑ ^ q ≤ ENNReal.ofReal R ^ q := by
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hq

/-- Quasiconvexity of `𝒵L(x,·)` for `C¹` test functions with compact support. -/
theorem Zenv_mul_le_C1 (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hLm : Measurable (uncurry L)) (hβ : 0 ≤ β)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (x : Sp N)
    {D : Set (Sp N)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDne : D.Nonempty)
    (hDf : volume (frontier D) = 0) (ξ : Mat m N) {g : Sp N → Tgt m} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (hgD : tsupport g ⊆ D) :
    Zenv L x ξ * volume D ≤ ∫⁻ y in D, Zenv L x (ξ + fderiv ℝ g y) := by
  have hZc := continuous_Zenv hp1 hp hLm hβ hR2 x
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose ψ hψ hψu hψg using fun j : ℕ => exists_Aff0_approx_of_contDiff (m := m) hD hDb hg hgs
    hgD (hε j)
  obtain ⟨R, hR⟩ := (hg.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hgs.fderiv (𝕜 := ℝ))
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  set B : ℝ≥0∞ := ENNReal.ofReal β * (1 + ENNReal.ofReal (‖ξ‖ + R + 1) ^ p.toReal)
  have hall : ∀ᵐ y ∂volume, ∀ j, ‖fderiv ℝ (ψ j) y - fderiv ℝ g y‖ ≤ 1 / ((j : ℝ) + 1) :=
    ae_all_iff.2 hψg
  have hlim : Tendsto (fun j => ∫⁻ y in D, Zenv L x (ξ + fderiv ℝ (ψ j) y)) atTop
      (𝓝 (∫⁻ y in D, Zenv L x (ξ + fderiv ℝ g y))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => B) (fun j => ?_) (fun j => ?_)
      ?_ ?_
    · exact hZc.measurable.comp (measurable_const.add (measurable_fderiv ℝ (ψ j)))
    · filter_upwards [ae_restrict_of_ae hall] with y hy
      suffices hn : ‖ξ + fderiv ℝ (ψ j) y‖ ≤ ‖ξ‖ + R + 1 by
        refine (hR2 x _).trans ?_
        have := enorm_rpow_le_of_norm_le hn (ENNReal.toReal_nonneg (a := p))
        simp only [B]; gcongr
      have h1 := hy j
      have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
      calc ‖ξ + fderiv ℝ (ψ j) y‖ ≤ ‖ξ‖ + ‖fderiv ℝ (ψ j) y‖ := norm_add_le _ _
        _ ≤ ‖ξ‖ + (‖fderiv ℝ g y‖ + 1) := by
            gcongr
            have := norm_le_insert' (fderiv ℝ (ψ j) y) (fderiv ℝ g y)
            linarith
        _ ≤ ‖ξ‖ + R + 1 := by linarith [hR y]
    · rw [lintegral_const]
      rw [Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (growth_ne_top' β ENNReal.toReal_nonneg _) hDb.measure_lt_top.ne
    · filter_upwards [ae_restrict_of_ae hall] with y hy
      refine (hZc.tendsto _).comp (tendsto_const_nhds.add ?_)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hy ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' hlim fun j => Zenv_mul_le_Aff0 x hD hDb hDne hDf ξ (hψ j)

/-- The convex majorant `η ↦ β(1 + |ξ + η|^q)`. -/
theorem convexENN_growth {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 1 ≤ q) (ξ : Mat m N) :
    ConvexENN (fun η : Mat m N => ENNReal.ofReal (β * (1 + ‖ξ + η‖ ^ q))) := by
  refine convexENN_of_nonneg_convexOn' (fun χ => by positivity) ?_
  have h1 := ((norm_rpow_convexOn' (m := m) (N := N) q hq).translate_right ξ)
  simp only [preimage_univ] at h1
  have h2 := (h1.add_const 1).smul hβ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := h2.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Function.comp_apply, Pi.add_apply, smul_eq_mul] at this ⊢
  linarith

theorem growth_eq_ofReal {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 0 ≤ q) (ζ : Mat m N) :
    ENNReal.ofReal β * (1 + ‖ζ‖ₑ ^ q) = ENNReal.ofReal (β * (1 + ‖ζ‖ ^ q)) := by
  rw [ENNReal.ofReal_mul hβ, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq]

/-- **Theorem `DacorognaTheorem-bis`, Sobolev form**: under (R₂), `𝒵L(x,·)` is quasiconvex for
the test functions of `W^{1,p}_0(Q_ρ)`. -/
theorem Zenv_mul_le_W1p0 (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hLm : Measurable (uncurry L)) (hβ : 0 ≤ β)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (x : Sp N) {ρ : ℝ}
    (hρ : 0 < ρ) (ξ : Mat m N) {u : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hu : u ∈ W1p0 p (cube ρ 0)) :
    Zenv L x ξ * volume (cube ρ (0 : Sp N)) ≤ ∫⁻ y in cube ρ 0, Zenv L x (ξ + u.2 y) := by
  set q := p.toReal
  have hq : 1 ≤ q := by have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have hpq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp
  have hZc := continuous_Zenv hp1 hp hLm hβ hR2 x
  set Q := cube ρ (0 : Sp N)
  have hQb : Bornology.IsBounded Q := isBounded_cube _ _
  have hQne : Q.Nonempty := ⟨0, by simp [Q, cube, Set.mem_pi]; intro _; linarith⟩
  set Ψ : Mat m N → ℝ≥0∞ := fun η => ENNReal.ofReal (β * (1 + ‖ξ + η‖ ^ q))
  have hΨc : Continuous Ψ := ENNReal.continuous_ofReal.comp (continuous_const.mul
    (continuous_const.add ((continuous_const.add continuous_id).norm.rpow_const
      fun _ => Or.inr (by linarith))))
  have hZΨ : ∀ η, Zenv L x (ξ + η) ≤ Ψ η := fun η => by
    show Zenv L x (ξ + η) ≤ ENNReal.ofReal (β * (1 + ‖ξ + η‖ ^ q))
    rw [← growth_eq_ofReal hβ (by linarith)]; exact hR2 x _
  have hdom : (0 : Mat m N) ∈ interior (dom Ψ) := by
    rw [show dom Ψ = univ from eq_univ_of_forall fun _ => ENNReal.ofReal_lt_top, interior_univ]
    exact mem_univ _
  have hu2 : MemLp u.2 p volume := hu.2.2.1
  have hΨe : ∀ η, Ψ η = ENNReal.ofReal β * (1 + ‖ξ + η‖ₑ ^ q) := fun η =>
    (growth_eq_ofReal hβ (by linarith) _).symm
  have hE : ∫⁻ z in Q, Ψ (u.2 z) < ⊤ := by
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
    have hint : ∫⁻ z, ‖u.2 z‖ₑ ^ q < ⊤ :=
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp hu2.2
    have hb : ∀ z, Ψ (u.2 z) ≤ ENNReal.ofReal β * (1 + 2 ^ (q - 1) * (‖ξ‖ₑ ^ q + ‖u.2 z‖ₑ ^ q)) :=
      fun z => by
        rw [hΨe]
        gcongr
        exact (ENNReal.rpow_le_rpow (enorm_add_le ξ (u.2 z)) (by linarith)).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)
    refine lt_of_le_of_lt (lintegral_mono hb) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [lintegral_add_left measurable_const]
    refine ENNReal.add_lt_top.2 ⟨by simpa using hQb.measure_lt_top, ?_⟩
    have h2t : (2 : ℝ≥0∞) ^ (q - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
    rw [lintegral_const_mul' _ _ h2t]
    refine ENNReal.mul_lt_top h2t.lt_top ?_
    rw [lintegral_add_left measurable_const]
    refine ENNReal.add_lt_top.2 ⟨?_, lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hint⟩
    simpa using ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) enorm_ne_top)
      hQb.measure_lt_top
  have hu' : u ∈ W1p0 (ENNReal.ofReal q) (cube ρ 0) := by rw [hpq]; exact hu
  obtain ⟨f, t, -, hfC, hfs, hfQ, -, hfae, hfE⟩ := exists_smooth_approx_W1p0 (m := m) hq hρ hu'
    (convexENN_growth hβ hq ξ) hΨc.lowerSemicontinuous hdom hE
  have hc : ∀ n, Zenv L x ξ * volume Q ≤ ∫⁻ y in Q, Zenv L x (ξ + fderiv ℝ (f n) y) := fun n =>
    Zenv_mul_le_C1 hp1 hp hLm hβ hR2 x (isOpen_cube _ _) hQb hQne (volume_frontier_cube _ _) ξ
      (hfC n) (hfs n) (hfQ n)
  -- reverse Fatou
  set c := Zenv L x ξ * volume Q
  set A := ∫⁻ y in Q, Zenv L x (ξ + u.2 y)
  set b := ∫⁻ y in Q, Ψ (u.2 y)
  have hbt : b ≠ ⊤ := hE.ne
  have hZm := hZc.measurable
  have hfm : ∀ n, Measurable fun y => fderiv ℝ (f n) y := fun n => measurable_fderiv ℝ (f n)
  have hu2m : AEMeasurable u.2 (volume.restrict Q) := hu2.1.aemeasurable.restrict
  have hA_le : A ≤ b := lintegral_mono fun y => hZΨ _
  have hAt : A ≠ ⊤ := ne_top_of_le_ne_top hbt hA_le
  have han : ∀ n, ∫⁻ y in Q, Zenv L x (ξ + fderiv ℝ (f n) y) ≤ ∫⁻ y in Q, Ψ (fderiv ℝ (f n) y) :=
    fun n => lintegral_mono fun y => hZΨ _
  have hcb : c ≤ b := ge_of_tendsto' hfE fun n => (hc n).trans (han n)
  have hpt : ∀ᵐ y ∂volume.restrict Q, Tendsto (fun n => Ψ (fderiv ℝ (f n) y) -
      Zenv L x (ξ + fderiv ℝ (f n) y)) atTop (𝓝 (Ψ (u.2 y) - Zenv L x (ξ + u.2 y))) := by
    filter_upwards [hfae] with y hy
    exact ENNReal.Tendsto.sub ((hΨc.tendsto _).comp hy)
      ((hZc.tendsto _).comp (tendsto_const_nhds.add hy)) (Or.inl ENNReal.ofReal_ne_top)
  have hfat : ∫⁻ y in Q, liminf (fun n => Ψ (fderiv ℝ (f n) y) -
      Zenv L x (ξ + fderiv ℝ (f n) y)) atTop ≤ liminf (fun n => ∫⁻ y in Q,
        (Ψ (fderiv ℝ (f n) y) - Zenv L x (ξ + fderiv ℝ (f n) y))) atTop :=
    lintegral_liminf_le fun n =>
      (hΨc.measurable.comp (hfm n)).sub (hZm.comp (measurable_const.add (hfm n)))
  have hleft : ∫⁻ y in Q, liminf (fun n => Ψ (fderiv ℝ (f n) y) -
      Zenv L x (ξ + fderiv ℝ (f n) y)) atTop = b - A := by
    rw [lintegral_congr_ae (hpt.mono fun y hy => hy.liminf_eq)]
    exact lintegral_sub' ((hZm.comp_aemeasurable (aemeasurable_const.add hu2m))) hAt
      (Eventually.of_forall fun y => hZΨ _)
  have hbn : ∀ n, ∫⁻ y in Q, Ψ (fderiv ℝ (f n) y) ≠ ⊤ := fun n => by
    obtain ⟨R, hR⟩ := ((hfC n).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      ((hfs n).fderiv (𝕜 := ℝ))
    have hle : ∀ y, Ψ (fderiv ℝ (f n) y) ≤ ENNReal.ofReal (β * (1 + (‖ξ‖ + R) ^ q)) := fun y => by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hβ)
      gcongr
      exact (norm_add_le _ _).trans (by linarith [hR y])
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQb.measure_lt_top.ne
  have hn : ∀ n, ∫⁻ y in Q, (Ψ (fderiv ℝ (f n) y) - Zenv L x (ξ + fderiv ℝ (f n) y)) ≤
      (∫⁻ y in Q, Ψ (fderiv ℝ (f n) y)) - c := fun n => by
    have hm : Measurable fun y => Zenv L x (ξ + fderiv ℝ (f n) y) :=
      hZm.comp (measurable_const.add (hfm n))
    rw [lintegral_sub hm
      (ne_top_of_le_ne_top (hbn n) (han n)) (Eventually.of_forall fun y => hZΨ _)]
    exact tsub_le_tsub_left (hc n) _
  have hlim2 : Tendsto (fun n => (∫⁻ y in Q, Ψ (fderiv ℝ (f n) y)) - c) atTop (𝓝 (b - c)) := by
    have := ENNReal.Tendsto.sub hfE (tendsto_const_nhds (x := c)) (Or.inl hbt)
    exact this
  have hkey : b - A ≤ b - c := by
    rw [← hleft]
    refine hfat.trans ?_
    rw [← hlim2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hn)
  exact (ENNReal.sub_le_sub_iff_left hcb hbt).1 hkey

/-! ### Measurability of `𝒵L` (Carathéodory) under (R₂) and (R₃) -/

/-- (R₃) passes to `𝒵L`: `𝒵L(x₁,ξ) ≤ t + (1+t) 𝒵L(x₂,ξ)`, `t = |λ(x₁) - λ(x₂)|`. -/
theorem Zenv_le_of_lambda (hLm : Measurable (uncurry L)) {lam : Sp N → ℝ}
    (hR3 : LambdaContinuity L lam) (x₁ x₂ : Sp N) (ξ : Mat m N) :
    Zenv L x₁ ξ ≤ ENNReal.ofReal |lam x₁ - lam x₂| +
      (1 + ENNReal.ofReal |lam x₁ - lam x₂|) * Zenv L x₂ ξ := by
  set t := ENNReal.ofReal |lam x₁ - lam x₂|
  have hY : volume (Ycube : Set (Sp N)) = 1 := volume_Ycube
  have ht1 : (1 + t) ≠ ⊤ := by simp [t]
  simp only [Zenv]
  rw [ENNReal.mul_iInf_of_ne (by simp) ht1, ENNReal.add_iInf]
  refine le_iInf fun φ => ?_
  rw [ENNReal.mul_iInf_of_ne (by simp) ht1, ENNReal.add_iInf]
  refine le_iInf fun hφ => (iInf₂_le φ hφ).trans ?_
  have hm : Measurable fun y => L x₂ (ξ + fderiv ℝ φ y) :=
    hLm.comp (measurable_const.prodMk (measurable_const.add (measurable_fderiv ℝ φ)))
  calc ∫⁻ y in Ycube, L x₁ (ξ + fderiv ℝ φ y) ≤
        ∫⁻ y in Ycube, (t + (1 + t) * L x₂ (ξ + fderiv ℝ φ y)) := by
        refine lintegral_mono fun y => ?_
        have := hR3 x₁ x₂ (ξ + fderiv ℝ φ y)
        calc L x₁ (ξ + fderiv ℝ φ y) ≤ t * (1 + L x₂ (ξ + fderiv ℝ φ y)) +
              L x₂ (ξ + fderiv ℝ φ y) := this
          _ = t + (1 + t) * L x₂ (ξ + fderiv ℝ φ y) := by ring
    _ = t + (1 + t) * ∫⁻ y in Ycube, L x₂ (ξ + fderiv ℝ φ y) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          hY, mul_one, lintegral_const_mul _ hm]

/-- Under (R₂) and (R₃), `x ↦ 𝒵L(x,ξ)` factors through `λ` by a Lipschitz function. -/
theorem exists_lipschitz_Zenv_comp (hLm : Measurable (uncurry L)) (hβ : 0 ≤ β) {q : ℝ}
    (hq : 0 ≤ q) (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ q)) {lam : Sp N → ℝ}
    (hR3 : LambdaContinuity L lam) (ξ : Mat m N) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ x, (Zenv L x ξ).toReal = G (lam x) := by
  classical
  set B : ℝ := β * (1 + ‖ξ‖ ^ q)
  have hB0 : 0 ≤ B := by positivity
  have hfin : ∀ x, Zenv L x ξ ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (growth_ne_top β hq ξ) (hR2 x ξ)
  have hle : ∀ x, (Zenv L x ξ).toReal ≤ B := fun x => by
    have := ENNReal.toReal_mono (growth_ne_top β hq ξ) (hR2 x ξ)
    rwa [growth_eq_ofReal hβ hq, ENNReal.toReal_ofReal (by positivity)] at this
  have hlip : ∀ x₁ x₂, (Zenv L x₁ ξ).toReal - (Zenv L x₂ ξ).toReal ≤
      (1 + B) * |lam x₁ - lam x₂| := fun x₁ x₂ => by
    have h := Zenv_le_of_lambda hLm hR3 x₁ x₂ ξ
    have hm : (1 + ENNReal.ofReal |lam x₁ - lam x₂|) * Zenv L x₂ ξ ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (hfin x₂)
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hm⟩) h
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hm, ENNReal.toReal_mul,
      ENNReal.toReal_add (by simp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_one] at h'
    have h2 := hle x₂
    have h3 : 0 ≤ (Zenv L x₂ ξ).toReal := ENNReal.toReal_nonneg
    nlinarith [abs_nonneg (lam x₁ - lam x₂)]
  -- the function on the range of `λ`
  set f : ℝ → ℝ := fun a => if h : ∃ x, lam x = a then (Zenv L h.choose ξ).toReal else 0
  have hf : ∀ x, f (lam x) = (Zenv L x ξ).toReal := fun x => by
    have h : ∃ y, lam y = lam x := ⟨x, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = h.choose := ⟨_, rfl⟩
    have e : lam y = lam x := hy ▸ h.choose_spec
    simp only [f, dif_pos h, ← hy]
    have h1 := hlip y x
    have h2 := hlip x y
    rw [e, sub_self, abs_zero, mul_zero] at h1
    rw [e, sub_self, abs_zero, mul_zero] at h2
    linarith
  have hfl : LipschitzOnWith ⟨1 + B, by positivity⟩ f (range lam) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    rw [hf x, hf y, Real.dist_eq, Real.dist_eq, abs_le]
    show -((1 + B) * |lam x - lam y|) ≤ _ ∧ _ ≤ (1 + B) * |lam x - lam y|
    constructor
    · have := hlip y x; rw [abs_sub_comm] at this; linarith
    · exact hlip x y
  obtain ⟨G, hG, hfG⟩ := hfl.extend_real
  exact ⟨G, hG.continuous, fun x => by rw [← hfG (mem_range_self x), hf]⟩

/-- **Measurability of `x ↦ 𝒵L(x, F(x))`** under (R₂), (R₃) (`𝒵L` is a Carathéodory integrand). -/
theorem aemeasurable_Zenv_comp (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hLm : Measurable (uncurry L))
    (hβ : 0 ≤ β) (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {lam : Sp N → ℝ} (hlam : AEStronglyMeasurable lam volume) (hR3 : LambdaContinuity L lam)
    {μ : Measure (Sp N)} (hμ : μ ≪ volume) {F : Sp N → Mat m N} (hF : AEMeasurable F μ) :
    AEMeasurable (fun x => Zenv L x (F x)) μ := by
  classical
  have hcol : ∀ ξ, AEMeasurable (fun x => Zenv L x ξ) μ := fun ξ => by
    obtain ⟨G, hG, hGe⟩ := exists_lipschitz_Zenv_comp hLm hβ ENNReal.toReal_nonneg hR2 hR3 ξ
    have e : (fun x => Zenv L x ξ) = fun x => ENNReal.ofReal (G (lam x)) := funext fun x => by
      rw [← hGe, ENNReal.ofReal_toReal (Zenv_ne_top_of_growth hR2 x ξ)]
    rw [e]
    exact (ENNReal.measurable_ofReal.comp_aemeasurable
      (hG.measurable.comp_aemeasurable hlam.aemeasurable)).mono_ac hμ
  set F' := hF.mk F
  have hF' : Measurable F' := hF.measurable_mk
  set s := hF'.stronglyMeasurable.approx
  have hs : ∀ x, Tendsto (fun k => s k x) atTop (𝓝 (F' x)) := hF'.stronglyMeasurable.tendsto_approx
  have hsimple : ∀ k, AEMeasurable (fun x => Zenv L x (s k x)) μ := fun k => by
    have e : (fun x => Zenv L x (s k x)) = fun x => ∑ b ∈ (s k).range,
        ((s k) ⁻¹' {b}).indicator (fun x => Zenv L x b) x := funext fun x => by
      rw [Finset.sum_eq_single (s k x)]
      · rw [indicator_of_mem (by simp)]
      · intro b _ hb
        rw [indicator_of_notMem (by simp; exact fun h => hb h.symm)]
      · intro h; exact absurd (SimpleFunc.mem_range_self _ x) h
    rw [e]
    exact Finset.aemeasurable_fun_sum _ fun b _ =>
      (hcol b).indicator (SimpleFunc.measurableSet_fiber (s k) b)
  have hlim : AEMeasurable (fun x => Zenv L x (F' x)) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop hsimple (Eventually.of_forall fun x =>
      ((continuous_Zenv hp1 hp hLm hβ hR2 x).tendsto _).comp (hs x))
  exact hlim.congr (hF.ae_eq_mk.mono fun x hx => by simp only [F', hx])

end R2

end StochHomog
