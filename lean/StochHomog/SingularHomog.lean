import StochHomog.HomogTheorem
import StochHomog.SecondTheorem
import StochHomog.LambdaScaling

/-!
# Theorem 3.19 (`Stochastic-Homog-Theorem`): stochastic homogenization, singular case

Under (H₀)–(H₁), (I₀)–(I₁), (𝒵I₂) and (I₄), for `ℙ`-a.e. `ω`,
`Γ(Lᵖ(O_ε,O))-lim I_ε(ω,·) = ∫_O W_hom(ω,∇u)`, with
`W_hom(ω,ξ) = inf_k k^{-N} 𝔼^𝓘[inf ∫_{]0,k[ᴺ∩E} 𝒵W(·,y,ξ+∇φ)](ω)`.

The proof follows the three steps of the proof of Theorem 3.16, with `𝒵W` in place of `W` and
the second `Γ`-convergence theorem in place of Theorem 3.3. The Lipschitz estimate
(`Lipschitz-EsTiMaTe-OnZW`) on `𝒵W` is a cited result (`CitedZLipschitz`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

variable (N m) in
/-- **Cited result** (eq. (`Lipschitz-EsTiMaTe-OnZW`)): if `𝒵L` is finite with
`𝒵L(x,ξ) ≤ β(1+|ξ|ᵖ)`, then `𝒵L(x,·)` is quasiconvex (Theorem `DacorognaTheorem-bis`,
[OAH-JPM-Leghmizi 2011]) and therefore satisfies
`|𝒵L(x,ξ) - 𝒵L(x,ζ)| ≤ L|ξ-ζ|(1+|ξ|^{p-1}+|ζ|^{p-1})` with `L` depending only on `β` (and
`p, m, N`) ([Dacorogna, Proposition 2.32 and Theorem 5.3]). -/
def CitedZLipschitz (p : ℝ≥0∞) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ L : ℝ, 0 ≤ L ∧ ∀ Lf : Sp N → Mat m N → ℝ≥0∞,
    Measurable (uncurry Lf) →
    (∀ x ξ, Zenv Lf x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) →
    ∀ x ξ ζ, Zenv Lf x ξ ≤ Zenv Lf x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))

/-- `𝒵W` is stationary if `W` is (Step 2 of the proof of Theorem 3.19). -/
theorem Zenv_stationary (S : DynSystem P N) {W : Ω → Sp N → Mat m N → ℝ≥0∞} {ω : Ω}
    (h : ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ) (z : Fin N → ℤ) (x : Sp N)
    (ξ : Mat m N) : Zenv (W ω) (x + zcast z) ξ = Zenv (W (S.T z ω)) x ξ := by
  simp only [Zenv, h z x]

/-- **Theorem 3.19** (`Stochastic-Homog-Theorem`). -/
theorem stochasticHomogenizationSingular [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    (hRel : CitedSingularRelaxation N m p) (hZL : CitedZLipschitz N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI4 : ∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ω) lam)
    (hSm : ∀ ξ A, IsOpen A → Bornology.IsBounded A →
      AEMeasurable (Sxi p (fun ω => Zenv (W ω)) (E S.toZAction H) ξ A) P)
    (hZm : ∀ᵐ ω ∂P, ∀ ε, MeasurableEnough (Zenv (Wscaled W ω ε))) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O => ∫⁻ x in O,
          HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O,
        HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
          HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (fun ε => Zenv (Wscaled W ω ε)) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H (fun ω => Zenv (W ω)) ξ ω) := by
  obtain ⟨L, hL, hLip⟩ := hZL β hβ.le
  have hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, Zenv (W ω) x ξ ≤ Zenv (W ω) x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))) :=
    hIZ2.mono fun ω h => hLip (W ω) (hWm ω) h
  obtain ⟨hA, hB⟩ := homog_limit hAK hp hOo hOb S hHY (fun ω => Zenv (W ω)) hα hβ.le hL
    (hI0.mono fun ω h => Zenv_stationary S h) (hI1.mono fun ω h => le_Zenv hp h) hIZ2 hI3 hSm
  refine ⟨?_, hB⟩
  obtain ⟨hC1, -, hC2, -⟩ := lemma314 (m := m) hAK hp hCE hBL S hHY hH0 hH1 hOo hOb
  filter_upwards [hA, hI1, hIZ2, hI4, hC1, hC2, hZm] with ω hAω h1 h2 h4 hd hext hZmω
  choose ℓ hT hH using hAω
  refine ⟨?_, fun ξ x hx y hy => (hH ξ x hx).1.trans (hH ξ y hy).1.symm⟩
  obtain ⟨lam, hlam, hcont⟩ := h4
  exact secondGammaConverges hp hOo hOb (isOpen_Oeps hOo _ hHY ω) (fun _ => sdiff_subset) hd hext
    hR hML hZ hRel (Wscaled W ω)
    (fun ε => (hWm ω).comp ((measurable_fst.const_smul ε⁻¹).prodMk measurable_snd)) hZmω
    hα hβ (fun ε x ξ => h1 _ ξ) (fun ε x ξ => h2 _ ξ)
    (fun x hx ξ => le_of_eq ((hH ξ x hx).1.trans (hH ξ x hx).2.symm))
    (fun ε => ⟨fun x => lam (ε⁻¹ • x), hlam.comp_smul ε⁻¹, fun x₁ x₂ ξ => hcont _ _ ξ⟩)

/-- **Proposition 3.17 (a), upper bound** (and Remark 3.20): `W_lim(ω,x,ξ) ≤ β(1+|ξ|ᵖ)` when
(I₂) (resp. (𝒵I₂)) holds at `ω`; by Theorem 3.16 (resp. 3.19) this is the bound on `W_hom`. -/
theorem HupperLim_le_growth {p : ℝ≥0∞} {Wε : ℝ → Sp N → Mat m N → ℝ≥0∞}
    {Oe : ℝ → Set (Sp N)} {β : ℝ}
    (hI2 : ∀ ε x ξ, Wε ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (x : Sp N)
    (ξ : Mat m N) :
    HupperLim p Wε Oe x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) := by
  set c := ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)
  have hH : ∀ ε ρ, Hrho p (Wε ε) (Oe ε) ρ x ξ ≤ c := by
    intro ε ρ
    refine (iInf₂_le _ (zero_mem_W1p0ae p (cube ρ x))).trans ?_
    have h1 : ∫⁻ y in cube ρ x, (Oe ε).indicator (fun y => Wε ε y (ξ + 0)) y ≤
        c * volume (cube ρ x) := by
      rw [← setLIntegral_const]
      refine lintegral_mono fun y => (indicator_le_self _ _ y).trans ?_
      simpa using hI2 ε y ξ
    calc (volume (cube ρ x))⁻¹ * ∫⁻ y in cube ρ x, (Oe ε).indicator (fun y => Wε ε y (ξ + 0)) y
        ≤ (volume (cube ρ x))⁻¹ * (c * volume (cube ρ x)) := by gcongr
      _ ≤ c := by
          by_cases h0 : volume (cube ρ x) = 0
          · simp [h0]
          · rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel h0 (volume_cube_ne_top ρ x),
              one_mul]
  unfold HupperLim
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun ρ => ?_)
  exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun ε => hH ε ρ)

end StochHomog
