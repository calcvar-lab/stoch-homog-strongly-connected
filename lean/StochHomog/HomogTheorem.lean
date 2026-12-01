import StochHomog.HomogLimit
import StochHomog.Theorem33

/-!
# Theorem 3.16 (`MainHomogenizatioN-TheoreM1`): stochastic homogenization

Under (H₀)–(H₁) and (I₀)–(I₃), for `ℙ`-a.e. `ω`,
`Γ(Lᵖ(O_ε,O))-lim I_ε(ω,·) = ∫_O W_hom(ω,∇u)`, with
`W_hom(ω,ξ) = inf_k k^{-N} 𝔼^𝓘[𝒮^ξ(]0,k[ᴺ)](ω)`.

`W_hom(·,ξ)` is a conditional expectation, defined up to a null set depending on `ξ`. We prove:
* for a.e. `ω`, (C₅) holds, the `Γ`-limit is `∫_O W_lim(ω,x,∇u(x))dx` with
  `W_lim = limsup_ρ limsup_ε 𝓗^ρ[W_ε;O_ε]`, and `W_lim(ω,x,ξ)` does not depend on `x ∈ O`;
* for every `ξ`, for a.e. `ω`, `W_lim(ω,x,ξ) = W_hom(ω,ξ)` for all `x ∈ O`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- `W_ε(ω,x,ξ) = W(ω,x/ε,ξ)`, eq. (`Equa0`). -/
noncomputable def Wscaled (W : Ω → Sp N → Mat m N → ℝ≥0∞) (ω : Ω) : ℝ → Sp N → Mat m N → ℝ≥0∞ :=
  fun ε x ξ => W ω (ε⁻¹ • x) ξ

/-- `W_hom(ω,ξ) = inf_{k ∈ ℕ*} k^{-N} 𝔼^𝓘[𝒮^ξ(]0,k[ᴺ)](ω)`. -/
noncomputable def Whom (p : ℝ≥0∞) (S : DynSystem P N) (H : Ω → Set (Sp N))
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (ξ : Mat m N) (ω : Ω) : ℝ :=
  ⨅ k : ℕ, (P[SxiR p W (E S.toZAction H) ξ (cubeK ((k : ℝ) + 1)) | S.invSigma]) ω /
    ((k : ℝ) + 1) ^ N

/-- The ratio `𝒮^ξ(ε⁻¹Q_ρ(x))(ω)/𝓛ᴺ(ε⁻¹Q_ρ(x))`. -/
noncomputable def Sratio (p : ℝ≥0∞) (W : Ω → Sp N → Mat m N → ℝ≥0∞) (Ee : Ω → Set (Sp N))
    (ξ : Mat m N) (ω : Ω) (ρ : ℝ) (x : Sp N) (ε : ℝ) : ℝ :=
  SxiR p W Ee ξ (cube (ρ / ε) (ε⁻¹ • x)) ω / volume.real (cube (ρ / ε) (ε⁻¹ • x))

/-- If the ratios converge to `ℓ` for every `ρ > 0`, then
`W_lim(ω,x,ξ) = limsup_ρ liminf_ε 𝓗^ρ = limsup_ρ limsup_ε 𝓗^ρ = ℓ`. -/
theorem HLim_eq_of_tendsto [NeZero N] {p : ℝ≥0∞} (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hHY : ∀ ω, H ω ⊆ Ycell) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) {β : ℝ} {ω : Ω}
    (hI2 : ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {x : Sp N} (hx : x ∈ O) (ξ : Mat m N) {ℓ : ℝ}
    (hlim : ∀ ρ, 0 < ρ → Tendsto (Sratio p W (E S.toZAction H) ξ ω ρ x) (𝓝[>] 0) (𝓝 ℓ)) :
    HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ = ENNReal.ofReal ℓ ∧
      HlowerLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ = ENNReal.ofReal ℓ := by
  have key : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Tendsto (fun ε => Hrho p (Wscaled W ω ε) (Oeps O S.toZAction H ω ε) ρ x ξ) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ℓ)) := by
    filter_upwards [eventually_Oeps_inter_cube hOo hOb S.toZAction H hHY ω hx,
      self_mem_nhdsWithin] with ρ hρ hρ0
    refine (ENNReal.tendsto_ofReal (hlim ρ hρ0)).congr' ?_
    filter_upwards [hρ, self_mem_nhdsWithin] with ε hε hε0
    have hε0' : (0 : ℝ) < ε := hε0
    rw [show Wscaled W ω ε = fun y ξ => W ω (ε⁻¹ • y) ξ from rfl, Hrho_eq_Sxi S.toZAction H W ω hε0' hρ0 x hε ξ]
    have hQ := volume_cube_pos (div_pos hρ0 hε0') (ε⁻¹ • x)
    have hQt := volume_cube_ne_top (ρ / ε) (ε⁻¹ • x)
    have hS := Sxi_ne_top W (E S.toZAction H) hI2 ξ (isBounded_cube (ρ / ε) (ε⁻¹ • x))
    unfold Sratio SxiR
    rw [measureReal_def, ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hQ.ne' hQt),
      ENNReal.ofReal_toReal hS, ENNReal.ofReal_toReal hQt, ENNReal.div_eq_inv_mul]
  constructor
  · unfold HupperLim
    rw [limsup_congr (key.mono fun ρ h => h.limsup_eq), limsup_const]
  · unfold HlowerLim
    rw [limsup_congr (key.mono fun ρ h => h.liminf_eq), limsup_const]

theorem continuous_lipMod_right (L α β q : ℝ) (hq : 0 < q) (ξ : Mat m N) :
    Continuous fun ζ : Mat m N => lipMod L α β q ξ ζ := by
  unfold lipMod
  have h1 : Continuous fun ζ : Mat m N => ‖ξ - ζ‖ := (continuous_const.sub continuous_id).norm
  have h2 : Continuous fun ζ : Mat m N => ‖ξ - ζ‖ ^ q := h1.rpow_const fun _ => Or.inr hq.le
  have h3 : Continuous fun ζ : Mat m N => ‖ζ‖ ^ q :=
    continuous_norm.rpow_const fun _ => Or.inr hq.le
  fun_prop

theorem continuous_lipMod_left (L α β q : ℝ) (hq : 0 < q) (ξ : Mat m N) :
    Continuous fun ζ : Mat m N => lipMod L α β q ζ ξ := by
  unfold lipMod
  have h1 : Continuous fun ζ : Mat m N => ‖ζ - ξ‖ := (continuous_id.sub continuous_const).norm
  have h2 : Continuous fun ζ : Mat m N => ‖ζ - ξ‖ ^ q := h1.rpow_const fun _ => Or.inr hq.le
  fun_prop

/-- Approximation of `ξ` by the dense sequence, with `max(Λ(ξ,ζ),Λ(ζ,ξ)) < 1/(n+1)`. -/
theorem exists_denseSeq_lipMod_lt (L α β q : ℝ) (hq : 0 < q) (ξ : Mat m N) (n : ℕ) :
    ∃ k, max (lipMod L α β q ξ (TopologicalSpace.denseSeq (Mat m N) k))
      (lipMod L α β q (TopologicalSpace.denseSeq (Mat m N) k) ξ) < 1 / ((n : ℝ) + 1) := by
  set U := {ζ : Mat m N | max (lipMod L α β q ξ ζ) (lipMod L α β q ζ ξ) < 1 / ((n : ℝ) + 1)}
  have hU : IsOpen U := isOpen_lt ((continuous_lipMod_right L α β q hq ξ).max
    (continuous_lipMod_left L α β q hq ξ)) continuous_const
  have hξ : ξ ∈ U := by
    show max (lipMod L α β q ξ ξ) (lipMod L α β q ξ ξ) < _
    simp only [lipMod, sub_self, norm_zero, mul_zero, zero_mul, zero_div, add_zero, max_self]
    positivity
  exact TopologicalSpace.denseRange_denseSeq (Mat m N) |>.exists_mem_open hU ⟨ξ, hξ⟩

/-- **Step 2 of the proof of Theorem 3.16** (for a general integrand `V` satisfying (I₀)–(I₃);
used for `V = W` in Theorem 3.16 and for `V = 𝒵W` in Theorem 3.19):
(a) for a.e. `ω` and every `ξ`, `limsup_ρ liminf_ε 𝓗^ρ = limsup_ρ limsup_ε 𝓗^ρ = ℓ(ω,ξ)` at every
`x ∈ O` (in particular (C₅)); (b) for every `ξ`, for a.e. `ω`, this limit is `W_hom(ω,ξ)`. -/
theorem homog_limit [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (V : Ω → Sp N → Mat m N → ℝ≥0∞)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, V ω (x + zcast z) ξ = V (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ V ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, V ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, V ω x ξ ≤ V ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p V (E S.toZAction H) ξ A) P) :
    (∀ᵐ ω ∂P, ∀ ξ, ∃ ℓ : ℝ,
      (∀ x ∈ O, ∀ ρ, 0 < ρ → Tendsto (Sratio p V (E S.toZAction H) ξ ω ρ x) (𝓝[>] 0) (𝓝 ℓ)) ∧
      ∀ x ∈ O,
      HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ξ = ENNReal.ofReal ℓ ∧
        HlowerLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ξ = ENNReal.ofReal ℓ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (Wscaled V ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H V ξ ω) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1; rwa [ENNReal.toReal_one] at this
  have herg : ∀ ξ, ∀ᵐ ω ∂P, ∀ ρ x, 0 < ρ →
      Tendsto (Sratio p V (E S.toZAction H) ξ ω ρ x) (𝓝[>] 0) (𝓝 (Whom p S H V ξ ω)) :=
    fun ξ => hAK P S _ (isSubadditiveProcess_Sxi S H V hI0 hI2 ξ (hSm ξ))
  refine ⟨?_, fun ξ => ?_⟩
  swap
  · filter_upwards [herg ξ, hI2] with ω h hω x hx
    exact (HLim_eq_of_tendsto S hHY hOo hOb V hω hx ξ fun ρ hρ => h ρ x hρ).1
  set d := TopologicalSpace.denseSeq (Mat m N)
  have hD : ∀ᵐ ω ∂P, ∀ n, ∀ ρ x, 0 < ρ →
      Tendsto (Sratio p V (E S.toZAction H) (d n) ω ρ x) (𝓝[>] 0) (𝓝 (Whom p S H V (d n) ω)) :=
    ae_all_iff.2 fun n => herg (d n)
  filter_upwards [hD, hI1, hI2, hI3] with ω hDω h1 h2 h3
  intro ξ
  choose k hk using exists_denseSeq_lipMod_lt (m := m) (N := N) L α β p.toReal
    (by linarith) ξ
  have happ : ∀ x ρ, 0 < ρ → ∀ n, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Sratio p V (E S.toZAction H) ξ ω ρ x ε -
        Sratio p V (E S.toZAction H) (d (k n)) ω ρ x ε| ≤ 1 / ((n : ℝ) + 1) := by
    intro x ρ hρ n
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hV : 0 < volume.real (cube (ρ / ε) (ε⁻¹ • x)) :=
      ENNReal.toReal_pos (volume_cube_pos (div_pos hρ hε0) _).ne' (volume_cube_ne_top _ _)
    have hab := abs_SxiR_sub_le hL hα hβ hq V (E S.toZAction H) h1 h2 h3 ξ (d (k n))
      (isBounded_cube (ρ / ε) (ε⁻¹ • x))
    unfold Sratio
    rw [← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    exact hab.trans (mul_le_mul_of_nonneg_right (hk n).le hV.le)
  have hlim : ∃ ℓ : ℝ, ∀ x ∈ O, ∀ ρ, 0 < ρ →
      Tendsto (Sratio p V (E S.toZAction H) ξ ω ρ x) (𝓝[>] 0) (𝓝 ℓ) := by
    by_cases hO : O.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hO
      have hcs : CauchySeq fun n => Whom p S H V (d (k n)) ω :=
        cauchySeq_of_approx (fun n => hDω (k n) 1 x₀ one_pos) (happ x₀ 1 one_pos)
      exact ⟨_, fun x _ ρ hρ =>
        tendsto_of_approx (fun n => hDω (k n) ρ x hρ) (happ x ρ hρ) hcs.tendsto_limUnder⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hO⟩
  obtain ⟨ℓ, hℓ⟩ := hlim
  exact ⟨ℓ, hℓ, fun x hx => HLim_eq_of_tendsto S hHY hOo hOb V h2 hx ξ (hℓ x hx)⟩

/-- **Theorem 3.16** (`MainHomogenizatioN-TheoreM1`). -/
theorem stochasticHomogenization [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p W (E S.toZAction H) ξ A) P) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O =>
          ∫⁻ x in O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H W ξ ω) := by
  obtain ⟨hA, hB⟩ := homog_limit hAK hp hOo hOb S hHY W hα hβ hL hI0 hI1 hI2 hI3 hSm
  refine ⟨?_, hB⟩
  obtain ⟨hC1, -, hC2, -⟩ := lemma314 (m := m) hAK hp hCE hBL S hHY hH0 hH1 hOo hOb
  filter_upwards [hA, hI1, hI2, hC1, hC2] with ω hAω h1 h2 hd hext
  choose ℓ hT hH using hAω
  refine ⟨?_, fun ξ x hx y hy => by rw [(hH ξ x hx).1, (hH ξ y hy).1]⟩
  exact gammaConverges_of_measurable hp hOo hOb (isOpen_Oeps hOo _ hHY ω)
    (fun _ => sdiff_subset) hd hext hR hML hZ (Wscaled W ω)
    (fun ε => (hWm ω).comp ((measurable_fst.const_smul ε⁻¹).prodMk measurable_snd)) hα hβ
    (fun ε x ξ => h1 _ ξ) (fun ε x ξ => h2 _ ξ)
    (fun x hx ξ => by rw [(hH ξ x hx).1, (hH ξ x hx).2])

/-- In the ergodic case, `𝔼^𝓘(X) = 𝔼(X)` a.e. -/
theorem condExp_ae_eq_integral_of_ergodic [IsProbabilityMeasure P] (S : DynSystem P N)
    (hE : S.IsErgodic) (X : Ω → ℝ) :
    P[X | S.invSigma] =ᵐ[P] fun _ => ∫ ω, X ω ∂P := by
  have hgm : Measurable[S.invSigma] (P[X | S.invSigma]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨c, hc⟩ : ∃ c, P[X | S.invSigma] =ᵐ[P] const Ω c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
    have hinv : S.IsInvariant (P[X | S.invSigma] ⁻¹' U) := hgm hU
    rcases hE _ hinv with h0 | h1
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
    · left
      rw [ae_iff]
      have := prob_compl_eq_zero_iff hinv.1 |>.2 h1
      simpa [preimage, compl_def] using this
  have hint : ∫ ω, (P[X | S.invSigma]) ω ∂P = ∫ ω, X ω ∂P := integral_condExp S.invSigma_le
  rw [integral_congr_ae hc] at hint
  simp only [const_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  rw [← hint]; exact hc

/-- **Theorem 3.16, ergodic case**: `W_hom` is deterministic,
`W_hom(ξ) = inf_k k^{-N} 𝔼[𝒮^ξ(]0,k[ᴺ)]`. -/
theorem Whom_ae_eq_of_ergodic [IsProbabilityMeasure P] {p : ℝ≥0∞} (S : DynSystem P N)
    (hE : S.IsErgodic) (H : Ω → Set (Sp N)) (W : Ω → Sp N → Mat m N → ℝ≥0∞) (ξ : Mat m N) :
    Whom p S H W ξ =ᵐ[P] fun _ => ⨅ k : ℕ,
      (∫ ω, SxiR p W (E S.toZAction H) ξ (cubeK ((k : ℝ) + 1)) ω ∂P) / ((k : ℝ) + 1) ^ N := by
  have h := ae_all_iff.2 fun k : ℕ =>
    condExp_ae_eq_integral_of_ergodic S hE (SxiR p W (E S.toZAction H) ξ (cubeK ((k : ℝ) + 1)))
  filter_upwards [h] with ω hω
  unfold Whom
  exact iInf_congr fun k => by rw [hω k]

end StochHomog
