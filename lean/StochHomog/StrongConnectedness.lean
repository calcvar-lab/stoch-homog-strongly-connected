import Homogenization.LowerBound

/-!
# Strong connectedness and `Lᵖ(O_ε, O)`-convergence (§2 of the paper)

Formalization of §2.1–2.2 of `Stoch-Homog-connect-sets`: the conditions `(C₁^ω)` (density) and
`(C₂^ω)` (local extension), the `Lᵖ(O_ε(ω), O)`-convergence of Khruslov and Marchenko
(Definition 2.4), Lemma `Lemma-Uniqueness-LpO-O-eps-cvg` (Lemma 2.5) and the
`Γ(Lᵖ(O_ε, O))`-lower and upper limits (Definition 2.9), for a fixed realization `ω`.

The family `{O_ε(ω)}_{ε>0}` is a map `Oe : ℝ → Set (Sp N)` and `ε → 0` is the filter `𝓝[>] 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### `Lᵖ(O_ε, O)`-convergence -/

/-- **Definition 2.4** (`Def-LpO-O-eps-cvg`): `u_ε → v` in `Lᵖ(O_ε, O)`, i.e.
`lim_{ε→0} ‖u_ε - v‖_{Lᵖ(O_ε)} = 0`. -/
def LpConv (p : ℝ≥0∞) (Oe : ℝ → Set (Sp N)) (u : ℝ → Sp N → Tgt m) (v : Sp N → Tgt m) :
    Prop :=
  Tendsto (fun ε => eLpNorm (u ε - v) p (volume.restrict (Oe ε))) (𝓝[>] 0) (𝓝 0)

/-- **Condition `(C₁^ω)`** (`HypComega1`): `𝟙_{O_ε} ⇀* ϱ` in `L^∞(O)` with `ϱ ∈ ]0,1]`, i.e.
`lim_{ε→0} ∫_{O_ε} g = ϱ ∫_O g` for all `g ∈ L¹(O)`. -/
def HasDensity (O : Set (Sp N)) (Oe : ℝ → Set (Sp N)) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∀ g : Sp N → ℝ, IntegrableOn g O →
    Tendsto (fun ε => ∫ x in Oe ε, g x) (𝓝[>] 0) (𝓝 (ρ * ∫ x in O, g x))

/-- **Lemma 2.5** (`Lemma-Uniqueness-LpO-O-eps-cvg`): under `(C₁^ω)`, the `Lᵖ(O_ε, O)`-limit is
unique. -/
theorem LpConv.unique {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {O : Set (Sp N)}
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ρ : ℝ} (hD : HasDensity O Oe ρ)
    {u : ℝ → Sp N → Tgt m} (hu : ∀ ε, AEStronglyMeasurable (u ε) (volume.restrict (Oe ε)))
    {v₁ v₂ : Sp N → Tgt m} (h₁ : MemLp v₁ p (volume.restrict O))
    (h₂ : MemLp v₂ p (volume.restrict O)) (c₁ : LpConv p Oe u v₁) (c₂ : LpConv p Oe u v₂) :
    v₁ =ᵐ[volume.restrict O] v₂ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmono : ∀ ε, volume.restrict (Oe ε) ≤ volume.restrict O :=
    fun ε => Measure.restrict_mono (hsub ε) le_rfl
  have h12 : MemLp (v₁ - v₂) p (volume.restrict O) := h₁.sub h₂
  -- Step 1: `‖v₁ - v₂‖_{Lᵖ(O_ε)} → 0`
  have hstep1 : Tendsto (fun ε => eLpNorm (v₁ - v₂) p (volume.restrict (Oe ε))) (𝓝[>] 0)
      (𝓝 0) := by
    have hsum : Tendsto (fun ε => eLpNorm (u ε - v₁) p (volume.restrict (Oe ε)) +
        eLpNorm (u ε - v₂) p (volume.restrict (Oe ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa using c₁.add c₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun ε => ?_)
    have hv₁ := h₁.1.mono_measure (hmono ε)
    have hv₂ := h₂.1.mono_measure (hmono ε)
    calc eLpNorm (v₁ - v₂) p (volume.restrict (Oe ε))
        = eLpNorm ((v₁ - u ε) + (u ε - v₂)) p (volume.restrict (Oe ε)) := by
          congr 1; abel
      _ ≤ eLpNorm (v₁ - u ε) p (volume.restrict (Oe ε)) +
          eLpNorm (u ε - v₂) p (volume.restrict (Oe ε)) :=
          eLpNorm_add_le (hv₁.sub (hu ε)) ((hu ε).sub hv₂) hp1
      _ = _ := by rw [eLpNorm_sub_comm]
  -- Step 2: `∫_{O_ε} ‖v₁ - v₂‖ᵖ → 0`
  set g : Sp N → ℝ := fun x => ‖(v₁ - v₂) x‖ ^ p.toReal with hg
  have hgint : IntegrableOn g O := h12.integrable_norm_rpow hp0 hp
  have hint : ∀ ε, ∫ x in Oe ε, g x =
      (eLpNorm (v₁ - v₂) p (volume.restrict (Oe ε))).toReal ^ p.toReal := by
    intro ε
    have hm : MemLp (v₁ - v₂) p (volume.restrict (Oe ε)) := h12.mono_measure (hmono ε)
    rw [hm.eLpNorm_eq_integral_rpow_norm hp0 hp, ENNReal.toReal_ofReal (by positivity),
      ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      inv_mul_cancel₀ hpr.ne', Real.rpow_one]
  have hstep2 : Tendsto (fun ε => ∫ x in Oe ε, g x) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hint]
    have h0 : Tendsto (fun ε => (eLpNorm (v₁ - v₂) p (volume.restrict (Oe ε))).toReal)
        (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstep1
    rw [ENNReal.toReal_zero] at h0
    simpa [Real.zero_rpow hpr.ne'] using h0.rpow_const (Or.inr hpr.le)
  -- Step 3: by `(C₁^ω)`, `ϱ ∫_O ‖v₁ - v₂‖ᵖ = 0`
  have hlim := tendsto_nhds_unique (hD.2.2 g hgint) hstep2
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

/-! ### Restriction of Sobolev functions and the local extension condition -/

/-- A weak gradient on `U` is a weak gradient on every subset of `U`. -/
theorem _root_.Homogenization.HasWeakGrad.mono {U V : Set (Sp N)} {φ : Sp N → Tgt m} {g : Sp N → Mat m N}
    (h : HasWeakGrad U φ g) (hVU : V ⊆ U) : HasWeakGrad V φ g :=
  fun ψ hψ hψc hψV v => h ψ hψ hψc (hψV.trans hVU) v

-- The restriction `w|_V ∈ W^{1,p}(V;ℝᵐ)` is `Homogenization.W1p.restrict` (from the library).

/-- `W^{1,p}_0(U;ℝᵐ)` in the sense of the paper: pairs `(φ, ∇φ)` with `φ ∈ W^{1,p}(ℝᴺ;ℝᵐ)` and
`φ = 0` **almost everywhere** outside `U` (for a cube `U`, this is `W^{1,p}_0(U;ℝᵐ)`). The library
`Homogenization` uses `W1p0`, where `φ = 0` everywhere outside `U`; every element of `W1p0ae` has
a representative in `W1p0` (`W1p0ae.indicator_mem`). -/
def W1p0ae (p : ℝ≥0∞) (U : Set (Sp N)) : Set ((Sp N → Tgt m) × (Sp N → Mat m N)) :=
  {φg | (∀ᵐ y, y ∉ U → φg.1 y = 0) ∧ MemLp φg.1 p volume ∧ MemLp φg.2 p volume ∧
    HasWeakGrad univ φg.1 φg.2}

theorem W1p0_subset_W1p0ae (p : ℝ≥0∞) (U : Set (Sp N)) :
    (W1p0 p U : Set ((Sp N → Tgt m) × (Sp N → Mat m N))) ⊆ W1p0ae p U :=
  fun _ h => ⟨Eventually.of_forall h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The representative `𝟙_U φ` of an element of `W1p0ae p U` belongs to `W1p0 p U`. -/
theorem W1p0ae.indicator_mem {p : ℝ≥0∞} {U : Set (Sp N)}
    {φg : (Sp N → Tgt m) × (Sp N → Mat m N)} (h : φg ∈ W1p0ae p U) :
    (U.indicator φg.1, φg.2) ∈ W1p0 p U ∧ U.indicator φg.1 =ᵐ[volume] φg.1 := by
  have hae : U.indicator φg.1 =ᵐ[volume] φg.1 := by
    filter_upwards [h.1] with y hy
    by_cases hyU : y ∈ U
    · rw [indicator_of_mem hyU]
    · rw [indicator_of_notMem hyU, hy hyU]
  refine ⟨⟨fun y hy => indicator_of_notMem hy _, (memLp_congr_ae hae).2 h.2.1, h.2.2.1, ?_⟩, hae⟩
  intro ψ hψ hψc hψU v
  rw [← h.2.2.2 ψ hψ hψc hψU v]
  exact integral_congr_ae (hae.mono fun y hy => by simp only [hy])

/-- An element of `W^{1,p}_0(Q;ℝᵐ)`, seen in `W^{1,p}(O;ℝᵐ)`. -/
def _root_.Homogenization.W1p.ofW1p0 {p : ℝ≥0∞} {Q : Set (Sp N)} (O : Set (Sp N))
    (w : (Sp N → Tgt m) × (Sp N → Mat m N)) (hw : w ∈ W1p0ae p Q) : W1p N m p O where
  toFun := w.1
  grad := w.2
  memLp := hw.2.1.restrict O
  memLp_grad := hw.2.2.1.restrict O
  weak := HasWeakGrad.mono hw.2.2.2 (subset_univ O)

/-- The extension property in `(C₂^ω)`, eq. (2.2), with constant `C`. -/
structure IsExtension {p : ℝ≥0∞} {O V : Set (Sp N)} (C : ℝ≥0)
    (P : W1p N m p V → W1p N m p O) : Prop where
  eq_on : ∀ v, (P v).toFun =ᵐ[volume.restrict V] v.toFun
  bound : ∀ v, eLpNorm (P v).toFun p (volume.restrict O) ≤ C * eLpNorm v.toFun p (volume.restrict V)
  bound_grad : ∀ v,
    eLpNorm (P v).grad p (volume.restrict O) ≤ C * eLpNorm v.grad p (volume.restrict V)

/-- **Condition `(C₂^ω)`** (`HypComega2`): there exist `C > 0` and `c ≥ 0` and, for every
`ε > 0`, an extension operator `P_ε : W^{1,p}(O_ε;ℝᵐ) → W^{1,p}(O;ℝᵐ)` satisfying (2.2) which is
local: if `w ∈ W^{1,p}_0(Q_ρ(x₀);ℝᵐ)` with `Q_ρ(x₀) ⊂ O`, then the extension by `0` outside `O` of
`P_ε(w|_{O_ε})` belongs to `W^{1,p}_0(Q_{ρ+2cε}(x₀);ℝᵐ)`, eq. (2.3), its gradient being the
extension by `0` of `∇P_ε(w|_{O_ε})`. -/
def HasLocalExtension (p : ℝ≥0∞) (O : Set (Sp N)) (Oe : ℝ → Set (Sp N)) (hsub : ∀ ε, Oe ε ⊆ O) :
    Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε →
    ∃ P : W1p N m p (Oe ε) → W1p N m p O, IsExtension C P ∧
      ∀ (ρ : ℝ) (x₀ : Sp N), cube ρ x₀ ⊆ O →
        ∀ (w : (Sp N → Tgt m) × (Sp N → Mat m N)) (hw : w ∈ W1p0ae p (cube ρ x₀)),
          (O.indicator (P ((W1p.ofW1p0 O w hw).restrict (hsub ε))).toFun,
            O.indicator (P ((W1p.ofW1p0 O w hw).restrict (hsub ε))).grad) ∈
              W1p0ae p (cube (ρ + 2 * c * ε) x₀)

/-- `(C₂^ω)` with prescribed constants `C` and `c`. -/
def HasLocalExtensionWith (p : ℝ≥0∞) (O : Set (Sp N)) (Oe : ℝ → Set (Sp N))
    (hsub : ∀ ε, Oe ε ⊆ O) (C : ℝ≥0) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ P : W1p N m p (Oe ε) → W1p N m p O, IsExtension C P ∧
      ∀ (ρ : ℝ) (x₀ : Sp N), cube ρ x₀ ⊆ O →
        ∀ (w : (Sp N → Tgt m) × (Sp N → Mat m N)) (hw : w ∈ W1p0ae p (cube ρ x₀)),
          (O.indicator (P ((W1p.ofW1p0 O w hw).restrict (hsub ε))).toFun,
            O.indicator (P ((W1p.ofW1p0 O w hw).restrict (hsub ε))).grad) ∈
              W1p0ae p (cube (ρ + 2 * c * ε) x₀)

/-- **Definition 2.6** (`Def-strong-connectedness`): `{O_ε}` is `p`-strongly connected when
`(C₁^ω)` and `(C₂^ω)` hold. -/
def IsStronglyConnected (p : ℝ≥0∞) (O : Set (Sp N)) (Oe : ℝ → Set (Sp N))
    (hsub : ∀ ε, Oe ε ⊆ O) : Prop :=
  (∃ ρ, HasDensity O Oe ρ) ∧ HasLocalExtension (m := m) p O Oe hsub

/-! ### `Γ(Lᵖ(O_ε, O))`-limits (Definition 2.9, for a fixed `ω`) -/

section Gamma

variable {p : ℝ≥0∞} {O : Set (Sp N)} {Oe : ℝ → Set (Sp N)}

/-- `Γ(Lᵖ(O_ε,O))-liminf_{ε→0} I_ε (u) = inf { liminf I_ε(u_ε) : u_ε → u in Lᵖ(O_ε,O) }`. -/
noncomputable def GammaLiminfOe (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (u : W1p N m p O) : ℝ≥0∞ :=
  ⨅ (v : ∀ ε, W1p N m p (Oe ε)) (_ : LpConv p Oe (fun ε => (v ε).toFun) u.toFun),
    liminf (fun ε => I ε (v ε)) (𝓝[>] 0)

/-- `Γ(Lᵖ(O_ε,O))-limsup_{ε→0} I_ε (u) = inf { limsup I_ε(u_ε) : u_ε → u in Lᵖ(O_ε,O) }`. -/
noncomputable def GammaLimsupOe (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (u : W1p N m p O) : ℝ≥0∞ :=
  ⨅ (v : ∀ ε, W1p N m p (Oe ε)) (_ : LpConv p Oe (fun ε => (v ε).toFun) u.toFun),
    limsup (fun ε => I ε (v ε)) (𝓝[>] 0)

/-- `{I_ε}` `Γ(Lᵖ(O_ε,O))`-converges to `I_lim` (for the fixed realization `ω`). -/
def GammaConvergesOe (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞) : Prop :=
  ∀ u, Ilim u ≤ GammaLiminfOe I u ∧ GammaLimsupOe I u ≤ Ilim u

theorem GammaLiminfOe_le_GammaLimsupOe (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (u : W1p N m p O) :
    GammaLiminfOe I u ≤ GammaLimsupOe I u :=
  iInf₂_mono fun _ _ => liminf_le_limsup

/-- The two inequalities of Definition 2.9 in the form used in the paper. -/
theorem gammaConvergesOe_iff (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞) :
    GammaConvergesOe I Ilim ↔ ∀ u, GammaLiminfOe I u = Ilim u ∧ GammaLimsupOe I u = Ilim u := by
  constructor
  · intro h u
    have h1 := (h u).1; have h2 := (h u).2
    have h3 := GammaLiminfOe_le_GammaLimsupOe I u
    exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩
  · intro h u
    exact ⟨(h u).1.ge, (h u).2.le⟩

end Gamma

end StochHomog
