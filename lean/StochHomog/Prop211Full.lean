import StochHomog.Final

/-!
# Proposition 2.11 in full: minimizing sequences, cluster points, attainment

`tendsto_thetaE_complete` gives `θ_ε → θ`. The full statement of Proposition 2.11 also says:
under (A₄) (`I_lim ≢ ∞`), every minimizing sequence of the problems `θ_ε` is relatively compact for
the `Lᵖ(O_ε,O)`-convergence, every cluster point `ū` has mean `κ` and satisfies
`lim θ_ε = F(ū) = θ`, so that `θ` is a minimum. This is `prop211_complete`, along sequences
`εₙ ↓ 0` (the meaning of "relatively compact" for a family indexed by `ε → 0`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `I_lim(u + c) ≤ I_lim(u)`: the `Γ`-limit inherits the invariance of `I_ε` under the addition
of constants. -/
theorem Ilim_addConst_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε))
    (hsub : ∀ ε, Oe ε ⊆ O)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞)
    (hIgrad : ∀ ε (u v : W1p N m p (Oe ε)), u.grad =ᵐ[volume.restrict (Oe ε)] v.grad →
      I ε u = I ε v)
    (hΓ : GammaConvergesOe I Ilim) (u : W1p N m p O) (c : Tgt m) :
    Ilim (W1p.addConst hOo hOb u c) ≤ Ilim u := by
  have hOeb : ∀ ε, Bornology.IsBounded (Oe ε) := fun ε => hOb.subset (hsub ε)
  refine ((hΓ _).1.trans (GammaLiminfOe_le_GammaLimsupOe I _)).trans ?_
  refine le_trans ?_ (hΓ u).2
  refine le_iInf₂ fun v hv => ?_
  refine (iInf₂_le (fun ε => W1p.addConst (hOeo ε) (hOeb ε) (v ε) c) ?_).trans (le_of_eq ?_)
  · have heq : ∀ ε, (W1p.addConst (hOeo ε) (hOeb ε) (v ε) c).toFun -
        (W1p.addConst hOo hOb u c).toFun = (v ε).toFun - u.toFun := fun ε => by
      simp only [W1p.addConst_toFun]; abel
    unfold LpConv at hv ⊢
    simpa only [heq] using hv
  · congr 1
    funext ε
    exact hIgrad ε _ _ (by rw [W1p.addConst_grad])

/-- Under (A₄), `θ < +∞`. -/
theorem theta_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) (hOpos : volume O ≠ 0) {Oe : ℝ → Set (Sp N)}
    (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞)
    (hIgrad : ∀ ε (u v : W1p N m p (Oe ε)), u.grad =ᵐ[volume.restrict (Oe ε)] v.grad →
      I ε u = I ε v)
    (hΓ : GammaConvergesOe I Ilim) (hA4 : ∃ u₀, Ilim u₀ ≠ ⊤) (ϱ : ℝ) (f : Sp N → Tgt m)
    (κ : Tgt m) : theta Ilim ϱ f κ < ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hA4
  have hOt : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hOt.lt_top⟩
  set w := W1p.addConst hOo hOb u₀ (κ - meanOn O u₀.toFun)
  have hw : meanOn O w.toFun = κ := by
    rw [W1p.addConst_toFun, meanOn_add_const hOpos hOt (u₀.memLp.integrable Fact.out)]
    abel
  have hIw : Ilim w ≠ ⊤ :=
    ne_top_of_le_ne_top hu₀ (Ilim_addConst_le hOo hOb hOeo hsub I Ilim hIgrad hΓ u₀ _)
  refine lt_of_le_of_lt (iInf₂_le w hw) ?_
  rw [energyLim, ← EReal.coe_ennreal_toReal hIw, ← EReal.coe_sub]
  exact EReal.coe_lt_top _

/-- **Proposition 2.11** (`Prop-Gamma-Cvg-Cvg-infimum`), full statement, with the hypotheses of
the paper (`O` bounded connected open with Lipschitz boundary, `1 < p < ∞`, (A₁)–(A₄) at the fixed
realization `ω`). Let `εₙ ↓ 0` and let `(uₙ)` be a minimizing sequence: `⨍_{O_{εₙ}} uₙ = κ` and
`F_{εₙ}(uₙ) ≤ θ_{εₙ} + εₙ`. Then
* (relative compactness) every subsequence of `(uₙ)` has a further subsequence converging in
  `Lᵖ(O_ε,O)` to some `ū ∈ W^{1,p}(O;ℝᵐ)`;
* (cluster points) every such limit `ū` satisfies `⨍_O ū = κ` and `F(ū) = θ`, i.e. `θ` is a
  minimum attained at `ū`, and `θ_ε → F(ū)`. -/
theorem prop211_complete [NeZero N] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p]
    (hp : p ≠ ⊤) (hp1 : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hOc : IsConnected O) (hLipO : HasLipschitzBoundary O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hD : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ ε u, ENNReal.ofReal K * ∫⁻ x in Oe ε, ‖(u : W1p N m p (Oe ε)).grad x‖ₑ ^ p.toReal ≤
      I ε u)
    (hIgrad : ∀ ε (u v : W1p N m p (Oe ε)), u.grad =ᵐ[volume.restrict (Oe ε)] v.grad →
      I ε u = I ε v)
    (hΓ : GammaConvergesOe I Ilim) (hA4 : ∃ u₀, Ilim u₀ ≠ ⊤)
    {f : Sp N → Tgt m} (hf : MemLp f q (volume.restrict O)) (κ : Tgt m)
    (ε : ℕ → ℝ) (hεa : StrictAnti ε) (hεpos : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, W1p N m p (Oe (ε n))) (hu : ∀ n, meanOn (Oe (ε n)) (u n).toFun = κ)
    (hmin : ∀ n, energy I f (ε n) (u n) ≤ thetaE I f κ (ε n) + (ε n : EReal)) :
    (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ū : W1p N m p O,
      Tendsto (fun n => eLpNorm ((u (ψ (φ n))).toFun - ū.toFun) p
        (volume.restrict (Oe (ε (ψ (φ n)))))) atTop (𝓝 0)) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ ū : W1p N m p O,
      Tendsto (fun n => eLpNorm ((u (φ n)).toFun - ū.toFun) p
        (volume.restrict (Oe (ε (φ n))))) atTop (𝓝 0) →
      meanOn O ū.toFun = κ ∧ energyLim Ilim ϱ f ū = theta Ilim ϱ f κ ∧
        Tendsto (thetaE I f κ) (𝓝[>] 0) (𝓝 (energyLim Ilim ϱ f ū))) := by
  obtain ⟨C₁, hPW⟩ := citedPoincareWirtinger (m := m) hp hOo hOb hOc hLipO
  have hR := citedRellich (m := m) hp1 hp hOo hOb hLipO
  have hOpos : volume O ≠ 0 := hOo.measure_ne_zero volume hOc.nonempty
  have hOfin : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have hθ := tendsto_thetaE_complete hp hp1 hOo hOb hOc hLipO hOeo hsub hD hC2 I Ilim hK hcoer
    hIgrad hΓ hf κ
  have hθt := theta_lt_top hOo hOb hOpos hOeo hsub I Ilim hIgrad hΓ hA4 ϱ f κ
  -- along any subsequence, `θ_{εₙ} + εₙ` is eventually `< c` for every real `c > θ`
  have hev : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ c : ℝ, theta Ilim ϱ f κ < c →
      ∀ᶠ n in atTop, energy I f (ε (φ n)) (u (φ n)) ≤ c := by
    intro φ hφ c hc
    obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hεφ : Tendsto (fun n => ε (φ n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hε0.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hεpos _⟩
    have h1 : ∀ᶠ n in atTop, thetaE I f κ (ε (φ n)) < b :=
      (hθ.comp hεφ).eventually (gt_mem_nhds hb1)
    have h2 : ∀ᶠ n in atTop, ε (φ n) < c - b :=
      (hε0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (by
        have : (b : EReal) < c := hb2; exact sub_pos.2 (by exact_mod_cast this)))
    filter_upwards [h1, h2] with n hn1 hn2
    refine (hmin (φ n)).trans ?_
    calc thetaE I f κ (ε (φ n)) + (ε (φ n) : EReal) ≤ (b : EReal) + (ε (φ n) : EReal) := by
          gcongr
      _ ≤ (b : EReal) + ((c - b : ℝ) : EReal) := by gcongr
      _ = c := by rw [← EReal.coe_add]; congr 1; ring
  obtain ⟨c₀, hc₀, -⟩ := EReal.lt_iff_exists_real_btwn.1 hθt
  refine ⟨fun ψ hψ => ?_, fun φ hφ ū hconv => ?_⟩
  · -- compactness, by `exists_subseq_of_energy_le` on a tail of the subsequence
    have hvolev : ∀ᶠ n in atTop, volume (Oe (ε (ψ n))) ≠ 0 := by
      have hεψ : Tendsto (fun n => ε (ψ n)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hε0.comp hψ.tendsto_atTop, Eventually.of_forall fun n => hεpos _⟩
      exact hεψ.eventually (eventually_volume_ne_zero hOfin hOpos hD)
    obtain ⟨n₀, hn₀⟩ := (hvolev.and (hev ψ hψ c₀ hc₀)).exists_forall_of_atTop
    set ψ' : ℕ → ℕ := fun n => ψ (n + n₀)
    have hψ' : StrictMono ψ' := hψ.comp (strictMono_id.add_const n₀)
    obtain ⟨φ, hφ, ū, hū⟩ := exists_subseq_of_energy_le hp hp1 hOb hPW hR hOeo hsub hC2 I hK hcoer
      hf (fun n => ε (ψ' n)) (fun n => hεpos _) (fun n => (hn₀ (n + n₀) (by omega)).1)
      (fun n => u (ψ' n)) (fun n => hu _) c₀ (fun n => (hn₀ (n + n₀) (by omega)).2)
    exact ⟨fun n => φ n + n₀, hφ.add_const n₀, ū, hū⟩
  · -- cluster points: mean `κ` and `F(ū) ≤ c` for every real `c > θ`
    have hid : ∀ c : ℝ, theta Ilim ϱ f κ < c →
        meanOn O ū.toFun = κ ∧ energyLim Ilim ϱ f ū ≤ c := fun c hc =>
      identify_limit hOfin hOpos hsub hD I Ilim hΓ hf ε hεa hεpos hε0 u hu φ hφ ū hconv
        (fun _ => c) tendsto_const_nhds (hev φ hφ c hc)
    have hmean := (hid c₀ hc₀).1
    have hle : energyLim Ilim ϱ f ū ≤ theta Ilim ϱ f κ := by
      refine EReal.le_of_forall_lt_iff_le.1 fun c hc => ?_
      exact (hid c hc).2
    have hge : theta Ilim ϱ f κ ≤ energyLim Ilim ϱ f ū := iInf₂_le ū hmean
    have heq := le_antisymm hle hge
    exact ⟨hmean, heq, heq ▸ hθ⟩

end StochHomog
