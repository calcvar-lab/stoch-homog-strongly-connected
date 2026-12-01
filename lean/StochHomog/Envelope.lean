import StochHomog.Compactness

/-!
# The envelopes `𝓗^ρ[W;O_ε]` and the functionals `I_ε` of Section 3

For a fixed realization `ω`, the random integrands `W_ε(ω,·,·)` are functions
`W ε : ℝᴺ → 𝕄 → [0,∞]` and the perforated domains are `O_ε = Oe ε`.

* `Hrho p W S ρ x ξ` is `𝓗^ρ[W;S](x,ξ)` of (1.4) (`H-rho-Def`):
  `inf { ⨍_{Q_ρ(x)} W(y, ξ + ∇φ(y)) 𝟙_S(y) dy : φ ∈ W^{1,p}_0(Q_ρ(x);ℝᵐ) }`;
* `intEnergy W Oe ε u = I_ε(u) = ∫_{O_ε} W_ε(x, ∇u(x)) dx`.

We also prove two auxiliary facts used in the proof of Proposition 3.1: the weak gradient is
unique (so the extension `P_ε(u)` and `u` have the same gradient on `O_ε`), and the uniqueness of
`Lᵖ(O_ε,O)`-limits (Lemma 2.5) along sequences `εₙ → 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `𝓗^ρ[W;S](x,ξ)`, eq. (1.4) (`H-rho-Def`). -/
noncomputable def Hrho (p : ℝ≥0∞) (W : Sp N → Mat m N → ℝ≥0∞) (S : Set (Sp N)) (ρ : ℝ)
    (x : Sp N) (ξ : Mat m N) : ℝ≥0∞ :=
  ⨅ φ ∈ (W1p0ae p (cube ρ x) : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
    (volume (cube ρ x))⁻¹ * ∫⁻ y in cube ρ x, S.indicator (fun y => W y (ξ + φ.2 y)) y

/-- `limsup_{ρ→0} liminf_{ε→0} 𝓗^ρ[W_ε;O_ε](x,ξ)`, the integrand of Proposition 3.1. -/
noncomputable def HlowerLim (p : ℝ≥0∞) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (Oe : ℝ → Set (Sp N))
    (x : Sp N) (ξ : Mat m N) : ℝ≥0∞ :=
  limsup (fun ρ => liminf (fun ε => Hrho p (W ε) (Oe ε) ρ x ξ) (𝓝[>] 0)) (𝓝[>] 0)

/-- `limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[W_ε;O_ε](x,ξ)`, the integrand of Proposition 3.2 and the
density `W_lim` of Theorem 3.3. -/
noncomputable def HupperLim (p : ℝ≥0∞) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (Oe : ℝ → Set (Sp N))
    (x : Sp N) (ξ : Mat m N) : ℝ≥0∞ :=
  limsup (fun ρ => limsup (fun ε => Hrho p (W ε) (Oe ε) ρ x ξ) (𝓝[>] 0)) (𝓝[>] 0)

/-- `I_ε(u) = ∫_{O_ε} W_ε(x, ∇u(x)) dx`. -/
noncomputable def intEnergy {p : ℝ≥0∞} (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (Oe : ℝ → Set (Sp N))
    (ε : ℝ) (u : W1p N m p (Oe ε)) : ℝ≥0∞ :=
  ∫⁻ x in Oe ε, W ε x (u.grad x)

theorem W1p0ae_mono {p : ℝ≥0∞} {U V : Set (Sp N)} (hUV : U ⊆ V) :
    (W1p0ae p U : Set ((Sp N → Tgt m) × (Sp N → Mat m N))) ⊆ W1p0ae p V :=
  fun _ h => ⟨h.1.mono fun _ hy hyV => hy fun hyU => hyV (hUV hyU), h.2⟩

/-! ### Uniqueness of the weak gradient -/

/-- If `ψ` is smooth with compact support in the open set `B` and `g ∈ Lᵖ(B)`, `p ≥ 1`, `B` bounded,
then `ψ g` is integrable. -/
theorem integrable_smul_of_tsupport {p : ℝ≥0∞} [Fact (1 ≤ p)] {B : Set (Sp N)}
    (hBb : Bornology.IsBounded B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Sp N → E} (hg : MemLp g p (volume.restrict B)) {ψ : Sp N → ℝ} (hψ : Continuous ψ)
    (hcs : HasCompactSupport ψ) (hts : tsupport ψ ⊆ B) :
    Integrable (fun y => ψ y • g y) := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBb.measure_lt_top⟩
  have hgi : IntegrableOn g B := hg.integrable Fact.out
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hcs
  have hint : IntegrableOn (fun y => ψ y • g y) B :=
    Integrable.smul_of_top_right (φ := ψ) hgi (memLp_top_of_bound hψ.aestronglyMeasurable C
      (Eventually.of_forall hC))
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hint
  intro y hy
  have : ψ y ≠ 0 := fun h => hy (by simp [h])
  exact hts (subset_tsupport _ this)

/-- **Uniqueness of the weak gradient** on a bounded open set: if `f = f'` a.e. on `B` and `g`,
`g'` are weak gradients in `Lᵖ(B)` of `f`, `f'`, then `g = g'` a.e. on `B`. -/
theorem HasWeakGrad.ae_eq_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {B : Set (Sp N)} (hBo : IsOpen B)
    (hBb : Bornology.IsBounded B) {f f' : Sp N → Tgt m} {g g' : Sp N → Mat m N}
    (hf : f =ᵐ[volume.restrict B] f') (hg : MemLp g p (volume.restrict B))
    (hg' : MemLp g' p (volume.restrict B)) (hw : HasWeakGrad B f g) (hw' : HasWeakGrad B f' g') :
    g =ᵐ[volume.restrict B] g' := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBb.measure_lt_top⟩
  have hcomp : ∀ j : Fin N, ∀ᵐ y ∂volume, y ∈ B →
      g y (Pi.single j 1) - g' y (Pi.single j 1) = 0 := by
    intro j
    set v : Sp N := Pi.single j 1
    set q : Sp N → Tgt m := fun y => g y v - g' y v
    have hqLp : MemLp q p (volume.restrict B) :=
      (hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)).sub
        (hg'.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v))
    have hqLoc : LocallyIntegrableOn q B :=
      IntegrableOn.locallyIntegrableOn (hqLp.integrable Fact.out)
    have h0 := hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hqLoc ?_
    · exact h0
    intro ψ hψ hcs hts
    have h1 := hw ψ hψ hcs hts v
    have h2 := hw' ψ hψ hcs hts v
    have heq : ∫ y, fderiv ℝ ψ y v • f y = ∫ y, fderiv ℝ ψ y v • f' y := by
      refine integral_congr_ae ?_
      have hf' : ∀ᵐ y ∂volume, y ∈ B → f y = f' y := (ae_restrict_iff' hBo.measurableSet).1 hf
      filter_upwards [hf'] with y hy
      by_cases hyB : y ∈ B
      · rw [hy hyB]
      · have hder : fderiv ℝ ψ y = 0 := by
          by_contra h
          exact hyB (hts (support_fderiv_subset ℝ (by simpa [Function.mem_support] using h)))
        simp [hder]
    have hi1 : Integrable (fun y => ψ y • g y v) :=
      integrable_smul_of_tsupport hBb (hg.continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ (Tgt m) v)) hψ.continuous hcs hts
    have hi2 : Integrable (fun y => ψ y • g' y v) :=
      integrable_smul_of_tsupport hBb (hg'.continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ (Tgt m) v)) hψ.continuous hcs hts
    have : ∫ y, ψ y • q y = (∫ y, ψ y • g y v) - ∫ y, ψ y • g' y v := by
      rw [show (fun y => ψ y • q y) = fun y => ψ y • g y v - ψ y • g' y v from by
        funext y; simp [q, smul_sub]]
      convert integral_sub hi1 hi2 using 1
    rw [this]
    rw [heq] at h1
    exact sub_eq_zero.mpr (neg_injective (h1.symm.trans h2))
  have hall : ∀ᵐ y ∂volume, ∀ j : Fin N, y ∈ B →
      g y (Pi.single j 1) - g' y (Pi.single j 1) = 0 := ae_all_iff.2 hcomp
  rw [EventuallyEq, ae_restrict_iff' hBo.measurableSet]
  filter_upwards [hall] with y hy hyB
  apply (matCoordEquiv m N).injective
  funext ij
  rcases ij with ⟨i, j⟩
  rw [matCoordEquiv_apply, matCoordEquiv_apply]
  have := congrFun (hy j hyB) i
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- The extension `P(v)` has the same gradient as `v` on `V` (from `P(v) = v` on `V`). -/
theorem IsExtension.grad_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {O V : Set (Sp N)} (hVo : IsOpen V)
    (hVb : Bornology.IsBounded V) (hVO : V ⊆ O) {C : ℝ≥0} {P : W1p N m p V → W1p N m p O}
    (hP : IsExtension C P) (v : W1p N m p V) :
    (P v).grad =ᵐ[volume.restrict V] v.grad :=
  HasWeakGrad.ae_eq_of_ae_eq hVo hVb (hP.eq_on v)
    ((P v).memLp_grad.mono_measure (Measure.restrict_mono hVO le_rfl)) v.memLp_grad
    ((P v).weak.mono hVO) v.weak

/-! ### Lemma 2.5 along sequences -/

/-- **Lemma 2.5** (`Lemma-Uniqueness-LpO-O-eps-cvg`) along any filter `l` with `εᵢ → 0⁺`: under
`(C₁^ω)`, if `uᵢ → v₁` and `uᵢ → v₂` in `Lᵖ(O_{εᵢ},O)`, then `v₁ = v₂` a.e. on `O`. -/
theorem lpLimit_unique' {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {O : Set (Sp N)}
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    {u : ι → Sp N → Tgt m} (hu : ∀ i, AEStronglyMeasurable (u i) (volume.restrict (Oe (ε i))))
    {v₁ v₂ : Sp N → Tgt m} (h₁ : MemLp v₁ p (volume.restrict O))
    (h₂ : MemLp v₂ p (volume.restrict O))
    (c₁ : Tendsto (fun i => eLpNorm (u i - v₁) p (volume.restrict (Oe (ε i)))) l (𝓝 0))
    (c₂ : Tendsto (fun i => eLpNorm (u i - v₂) p (volume.restrict (Oe (ε i)))) l (𝓝 0)) :
    v₁ =ᵐ[volume.restrict O] v₂ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmono : ∀ e, volume.restrict (Oe e) ≤ volume.restrict O :=
    fun e => Measure.restrict_mono (hsub e) le_rfl
  have h12 : MemLp (v₁ - v₂) p (volume.restrict O) := h₁.sub h₂
  have hstep1 : Tendsto (fun i => eLpNorm (v₁ - v₂) p (volume.restrict (Oe (ε i)))) l (𝓝 0) := by
    have hsum := c₁.add c₂
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun i => ?_)
    have hv₁ := h₁.1.mono_measure (hmono (ε i))
    have hv₂ := h₂.1.mono_measure (hmono (ε i))
    calc eLpNorm (v₁ - v₂) p (volume.restrict (Oe (ε i)))
        = eLpNorm ((v₁ - u i) + (u i - v₂)) p (volume.restrict (Oe (ε i))) := by
          congr 1; abel
      _ ≤ eLpNorm (v₁ - u i) p (volume.restrict (Oe (ε i))) +
          eLpNorm (u i - v₂) p (volume.restrict (Oe (ε i))) :=
          eLpNorm_add_le (hv₁.sub (hu i)) ((hu i).sub hv₂) hp1
      _ = _ := by rw [eLpNorm_sub_comm]
  set g : Sp N → ℝ := fun x => ‖(v₁ - v₂) x‖ ^ p.toReal with hg
  have hgint : IntegrableOn g O := h12.integrable_norm_rpow hp0 hp
  have hint : ∀ e, ∫ x in Oe e, g x =
      (eLpNorm (v₁ - v₂) p (volume.restrict (Oe e))).toReal ^ p.toReal := by
    intro e
    have hm : MemLp (v₁ - v₂) p (volume.restrict (Oe e)) := h12.mono_measure (hmono e)
    rw [hm.eLpNorm_eq_integral_rpow_norm hp0 hp, ENNReal.toReal_ofReal (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      inv_mul_cancel₀ hpr.ne', Real.rpow_one]
  have hstep2 : Tendsto (fun i => ∫ x in Oe (ε i), g x) l (𝓝 0) := by
    simp_rw [hint]
    have h0 : Tendsto (fun i => (eLpNorm (v₁ - v₂) p (volume.restrict (Oe (ε i)))).toReal)
        l (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstep1
    rw [ENNReal.toReal_zero] at h0
    simpa [Real.zero_rpow hpr.ne'] using h0.rpow_const (Or.inr hpr.le)
  have hlim := tendsto_nhds_unique ((hD.2.2 g hgint).comp hε) hstep2
  have hzero : ∫ x in O, g x = 0 := by
    rcases mul_eq_zero.1 hlim with h | h
    · exact absurd h hD.1.ne'
    · exact h
  have hae : g =ᵐ[volume.restrict O] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hgint).1 hzero
  filter_upwards [hae] with x hx
  have : ‖(v₁ - v₂) x‖ = 0 := by
    simpa [hg, Real.rpow_eq_zero (norm_nonneg _) hpr.ne'] using hx
  simpa [sub_eq_zero] using this

end StochHomog
