import StochHomog.Assembly
import StochHomog.ZenvMeasurable

/-!
# Theorem 3.19 without the hypothesis `hZj`

* `aemeasurable_Sxi_ae`: the measurability of `ω ↦ 𝒮^ξ(A)(ω)` (footnote in the proof of
  Theorem 3.16) only needs the a.e.-measurability, for `P ⊗ 𝓛ᴺ`, of
  `(ω, y) ↦ V(ω, y, ξ + G(y))` for Borel `G`;
* `aemeasurable_comp_of_continuous` (Carathéodory, in `ZenvMeasurableEnough.lean`): this holds if every section
  `V(·,·,ζ)` is a.e.-measurable and `V(ω,y,·)` is continuous for a.e. `(ω,y)`;
* for `V = 𝒵W`: the sections are a.e.-measurable (`aemeasurable_Zenv_section`, measurable
  projection), and `𝒵W(ω,y,·)` is continuous under (𝒵I₂) (`continuous_Zenv`);
* `prop_A14_measurability` (**Proposition A.14** of the paper) and `coro_A15b_measurability`
  (**Corollary A.15(b)**), with the abstract Tonelli step `aemeasurable_lintegral_indicator`;
  Corollary A.15(a) is `measurableEnough_Zenv_analytic` (`ZenvMeasurableEnough.lean`);
* `Sxi_Zenv_aemeasurable_of_randomIntegrand`: hence `hSm` for `𝒵W` when `W` is a random
  integrand, which removes `hZj` from Theorem 3.19 and Corollary 5.1.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Corollary A.15(b), abstract form** (Tonelli for the completed product): if
`(ω, y) ↦ V(ω, y, ξ + G(y))` is a.e.-measurable for `P ⊗ 𝓛ᴺ` and `{(ω, y) : y ∈ E(ω)}` is
measurable, then `ω ↦ ∫_A V(ω, y, ξ + G(y)) 𝟙_{E(ω)}(y) dy` is a.e.-measurable for `P`. -/
theorem aemeasurable_lintegral_indicator [SFinite P] (V : Ω → Sp N → Mat m N → ℝ≥0∞)
    (Ee : Ω → Set (Sp N)) (hEm : MeasurableSet {q : Ω × Sp N | q.2 ∈ Ee q.1})
    (ξ : Mat m N) (G : Sp N → Mat m N)
    (hV : AEMeasurable (fun q : Ω × Sp N => V q.1 q.2 (ξ + G q.2)) (P.prod volume))
    (A : Set (Sp N)) :
    AEMeasurable (fun ω => ∫⁻ y in A, (Ee ω).indicator (fun y => V ω y (ξ + G y)) y) P := by
  have hF : AEMeasurable (fun q : Ω × Sp N =>
      {q : Ω × Sp N | q.2 ∈ Ee q.1}.indicator (fun q => V q.1 q.2 (ξ + G q.2)) q)
      (P.prod (volume.restrict A)) := by
    have h := (hV.indicator hEm).restrict (s := univ ×ˢ A)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
  exact hF.lintegral_prod_right'

theorem aemeasurable_Sxi_ae [SFinite P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (V : Ω → Sp N → Mat m N → ℝ≥0∞)
    (Ee : Ω → Set (Sp N)) (hEm : MeasurableSet {q : Ω × Sp N | q.2 ∈ Ee q.1}) {L : ℝ}
    (hL : 0 ≤ L)
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, V ω x ξ ≤ V ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (ξ : Mat m N)
    (hVae : ∀ G : Sp N → Mat m N, Measurable G →
      AEMeasurable (fun q : Ω × Sp N => V q.1 q.2 (ξ + G q.2)) (P.prod volume))
    {A : Set (Sp N)} (hAb : Bornology.IsBounded A) :
    AEMeasurable (Sxi p V Ee ξ A) P := by
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p); rwa [ENNReal.toReal_one] at this
  have hpq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hAf : volume A ≠ ⊤ := hAb.measure_lt_top.ne
  obtain ⟨D, hDW, hDc, hDdense⟩ := exists_countable_W1p0ae_dense (m := m) hp A
  set J : Ω → (Sp N → Tgt m) × (Sp N → Mat m N) → ℝ≥0∞ := fun ω φ =>
    ∫⁻ y in A, (Ee ω).indicator (fun y => V ω y (ξ + φ.2 y)) y
  -- measurable versions of the gradients
  have hmk : ∀ φ ∈ (W1p0ae (m := m) p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
      ∃ G : Sp N → Mat m N, Measurable G ∧ φ.2 =ᵐ[volume] G := fun φ hφ =>
    ⟨hφ.2.2.1.1.mk _, hφ.2.2.1.1.stronglyMeasurable_mk.measurable, hφ.2.2.1.1.ae_eq_mk⟩
  have hJcongr : ∀ ω φ (G : Sp N → Mat m N), φ.2 =ᵐ[volume] G →
      J ω φ = ∫⁻ y in A, (Ee ω).indicator (fun y => V ω y (ξ + G y)) y := fun ω φ G hG => by
    refine lintegral_congr_ae (ae_restrict_of_ae (hG.mono fun y hy => ?_))
    simp only [indicator, hy]
  have hJm : ∀ φ ∈ D, AEMeasurable (fun ω => J ω φ) P := by
    intro φ hφ
    obtain ⟨G, hGm, hG⟩ := hmk φ (hDW hφ)
    have heq : (fun ω => J ω φ) = fun ω => ∫⁻ y in A,
        (Ee ω).indicator (fun y => V ω y (ξ + G y)) y := funext fun ω => hJcongr ω φ G hG
    rw [heq]
    exact aemeasurable_lintegral_indicator V Ee hEm ξ G (hVae G hGm) A
  set f : Ω → ℝ≥0∞ := fun ω => ⨅ φ ∈ D, J ω φ
  have hfm : AEMeasurable f P := AEMeasurable.biInf D hDc hJm
  refine hfm.congr ?_
  filter_upwards [hI3] with ω h3
  symm
  refine le_antisymm (biInf_mono hDW) (le_iInf₂ fun φ hφ => ?_)
  obtain ⟨φs, hφsD, hconv⟩ := hDdense φ hφ
  choose G hGm hG using fun n => hmk (φs n) (hDW (hφsD n))
  obtain ⟨G₀, hG₀m, hG₀⟩ := hmk φ hφ
  have hG₀L : MemLp G₀ (ENNReal.ofReal p.toReal) (volume.restrict A) := by
    rw [hpq]; exact (hφ.2.2.1.ae_eq hG₀).restrict A
  have hconv' : Tendsto (fun n => eLpNorm (G n - G₀) (ENNReal.ofReal p.toReal)
      (volume.restrict A)) atTop (𝓝 0) := by
    rw [hpq]
    refine hconv.congr fun n => eLpNorm_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hG n, hG₀] with y h1 h2
    simp only [Pi.sub_apply, h1, h2]
  have hus := liminf_lintegral_indicator_le hp1 hAf hL (h3 ·) (Ee ω) ξ hGm hG₀m hG₀L hconv'
  calc f ω ≤ liminf (fun n => J ω (φs n)) atTop :=
        le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
          iInf₂_le (f := fun φ (_ : φ ∈ D) => J ω φ) (φs n) (hφsD n))
    _ = liminf (fun n => ∫⁻ y in A, (Ee ω).indicator (fun y => V ω y (ξ + G n y)) y) atTop := by
        congr 1; funext n; exact hJcongr ω (φs n) (G n) (hG n)
    _ ≤ ∫⁻ y in A, (Ee ω).indicator (fun y => V ω y (ξ + G₀ y)) y := hus
    _ = J ω φ := (hJcongr ω φ G₀ hG₀).symm


/-- **Proposition A.14** (`Lemma-Measurability-ZW`): if `W` is a random integrand (measurable
in `(ω, x, ξ)`) with `𝒵W ≤ β(1 + |ξ|ᵖ)` for `P`-a.e. `ω`, then for every `ξ` and every Borel
`G`, `(ω, x) ↦ 𝒵W(ω, x, ξ + G(x))` is measurable for the completion of `𝓕 ⊗ 𝓑(ℝᴺ)` by
`P ⊗ 𝓛ᴺ` (a.e.-measurability). Measurable projection (`aemeasurable_Zenv_section`) and
Carathéodory (`aemeasurable_comp_of_continuous`). -/
theorem prop_A14_measurability [NeZero N] [SFinite P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2) {β : ℝ} (hβ : 0 ≤ β)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (ξ : Mat m N) {G : Sp N → Mat m N} (hG : Measurable G) :
    AEMeasurable (fun q : Ω × Sp N => Zenv (W q.1) q.2 (ξ + G q.2)) (P.prod volume) := by
  have hWm : ∀ ω, Measurable (uncurry (W ω)) := measurable_uncurry_of_randomIntegrand hWj
  have hcont : ∀ᵐ q ∂(P.prod volume), Continuous fun ζ => Zenv (W q.1) q.2 ζ := by
    have h := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure (Sp N)))).ae
      (hIZ2.mono fun ω h q => continuous_Zenv Fact.out hp (hWm ω) hβ h q)
    exact h.mono fun q hq => hq q.2
  exact aemeasurable_comp_of_continuous (μ := P.prod volume)
    (fun q ζ => Zenv (W q.1) q.2 ζ) (fun ζ => aemeasurable_Zenv_section P W hWj ζ)
    hcont (G := fun q => ξ + G q.2) (measurable_const.add (hG.comp measurable_snd))

/-- **Corollary A.15(b)** (`Remark-Measurability-ZW`(b)): under the assumptions of
Proposition A.14 and (H₁), for every `ξ`, every Borel `G` and every `A`,
`ω ↦ ∫_A 𝒵W(ω, y, ξ + G(y)) 𝟙_{E(ω)}(y) dy` is measurable for the `P`-completion of `𝓕`
(a.e.-measurability; it is `𝓕`-measurable when `(Ω, 𝓕, P)` is complete). -/
theorem coro_A15b_measurability [NeZero N] [SFinite P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2) {β : ℝ} (hβ : 0 ≤ β)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (ξ : Mat m N) {G : Sp N → Mat m N} (hG : Measurable G) (A : Set (Sp N)) :
    AEMeasurable (fun ω => ∫⁻ y in A,
      (E S.toZAction H ω).indicator (fun y => Zenv (W ω) y (ξ + G y)) y) P :=
  aemeasurable_lintegral_indicator (fun ω => Zenv (W ω)) _ (measurableSet_graph_E S hH1) ξ G
    (prop_A14_measurability hp W hWj hβ hIZ2 ξ hG) A

/-- **`hSm` for `𝒵W`** when `W` is a random integrand (measurable in `(ω, x, ξ)`) satisfying
(𝒵I₂): no measurability hypothesis on `𝒵W` is needed. -/
theorem Sxi_Zenv_aemeasurable_of_randomIntegrand [NeZero N] [SFinite P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2) {β : ℝ} (hβ : 0 ≤ β)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) :
    ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p (fun ω => Zenv (W ω)) (E S.toZAction H) ξ A) P := by
  intro ξ A _ hAb
  have hWm : ∀ ω, Measurable (uncurry (W ω)) := measurable_uncurry_of_randomIntegrand hWj
  obtain ⟨L, hL, hLip⟩ := citedZLipschitz (N := N) (m := m) Fact.out hp β hβ
  have hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, Zenv (W ω) x ξ ≤ Zenv (W ω) x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))) :=
    hIZ2.mono fun ω h => hLip (W ω) (hWm ω) h
  exact aemeasurable_Sxi_ae hp (fun ω => Zenv (W ω)) _ (measurableSet_graph_E S hH1) hL hI3 ξ
    (fun G hG => prop_A14_measurability hp W hWj hβ hIZ2 ξ hG) hAb

end StochHomog
