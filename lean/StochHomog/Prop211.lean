import StochHomog.MinimizationAux
import StochHomog.GammaSeq

/-!
# Proposition 2.11: convergence of minimum problems

Formalization of Proposition `Prop-Gamma-Cvg-Cvg-infimum` (Proposition 2.11), for a fixed
realization `ω`. The functionals are `I_ε : W^{1,p}(O_ε;ℝᵐ) → [0,∞]`; as in the paper, only the
following properties are used:
* `I_ε(u)` depends only on `∇u` (true for the integral functionals (1.1));
* the coercivity `(A₂)`: `I_ε(u) ≥ K ∫_{O_ε} |∇u|ᵖ`;
* the `Γ(Lᵖ(O_ε,O))`-convergence `(A₃)` to `I_lim`, with `I_lim ≢ ∞` `(A₄)`.

The values `I_ε(u) - ∫_{O_ε} f · u` lie in `[-∞, ∞]` (`EReal`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `|∫_S h · u| ≤ m ‖h‖_{L^q(S)} ‖u‖_{Lᵖ(S)}`. -/
theorem enorm_lin_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {S : Set (Sp N)}
    {h u : Sp N → Tgt m} (hh : AEStronglyMeasurable h (volume.restrict S))
    (hu : AEStronglyMeasurable u (volume.restrict S)) :
    ‖lin h S u‖ₑ ≤ (m : ℝ≥0) * eLpNorm h q (volume.restrict S) * eLpNorm u p (volume.restrict S) :=
  calc ‖lin h S u‖ₑ ≤ ∫⁻ x in S, ‖dot (h x) (u x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun x => dot (h x) (u x)) 1 (volume.restrict S) :=
        (eLpNorm_one_eq_lintegral_enorm (f := fun x => dot (h x) (u x))).symm
    _ ≤ _ := eLpNorm_dot_le (p := p) (q := q) hh hu

/-- The energy `F_ε(u) = I_ε(u) - ∫_{O_ε} f · u`. -/
noncomputable def energy {p : ℝ≥0∞} {Oe : ℝ → Set (Sp N)} (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞)
    (f : Sp N → Tgt m) (ε : ℝ) (u : W1p N m p (Oe ε)) : EReal :=
  (I ε u : EReal) - (lin f (Oe ε) u.toFun : EReal)

/-- `θ_ε = inf { F_ε(u) : u ∈ W^{1,p}(O_ε;ℝᵐ), ⨍_{O_ε} u = κ }`. -/
noncomputable def thetaE {p : ℝ≥0∞} {Oe : ℝ → Set (Sp N)} (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞)
    (f : Sp N → Tgt m) (κ : Tgt m) (ε : ℝ) : EReal :=
  ⨅ (u : W1p N m p (Oe ε)) (_ : meanOn (Oe ε) u.toFun = κ), energy I f ε u

/-- The limit energy `F(u) = I_lim(u) - ϱ ∫_O f · u`. -/
noncomputable def energyLim {p : ℝ≥0∞} {O : Set (Sp N)} (Ilim : W1p N m p O → ℝ≥0∞)
    (ϱ : ℝ) (f : Sp N → Tgt m) (u : W1p N m p O) : EReal :=
  (Ilim u : EReal) - ((ϱ * lin f O u.toFun : ℝ) : EReal)

/-- `θ = inf { F(u) : u ∈ W^{1,p}(O;ℝᵐ), ⨍_O u = κ }`. -/
noncomputable def theta {p : ℝ≥0∞} {O : Set (Sp N)} (Ilim : W1p N m p O → ℝ≥0∞) (ϱ : ℝ)
    (f : Sp N → Tgt m) (κ : Tgt m) : EReal :=
  ⨅ (u : W1p N m p O) (_ : meanOn O u.toFun = κ), energyLim Ilim ϱ f u

theorem energy_eq_coe {p : ℝ≥0∞} {Oe : ℝ → Set (Sp N)} (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞)
    (f : Sp N → Tgt m) {ε : ℝ} {u : W1p N m p (Oe ε)} (hI : I ε u ≠ ⊤) :
    energy I f ε u = (((I ε u).toReal - lin f (Oe ε) u.toFun : ℝ) : EReal) := by
  rw [energy, ← EReal.coe_ennreal_toReal hI, EReal.coe_sub]

theorem energy_eq_top {p : ℝ≥0∞} {Oe : ℝ → Set (Sp N)} (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞)
    (f : Sp N → Tgt m) {ε : ℝ} {u : W1p N m p (Oe ε)} (hI : I ε u = ⊤) :
    energy I f ε u = ⊤ := by
  rw [energy, hI, EReal.coe_ennreal_top, EReal.top_sub_coe]

theorem one_lt_toReal_of_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) : 1 < p.toReal := by
  have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  rwa [ENNReal.toReal_one] at this

/-- The constant of the lower bound of Step 2 of the proof of Proposition 2.11. -/
noncomputable def lowerConst (p q : ℝ≥0∞) (O : Set (Sp N)) (f : Sp N → Tgt m) (κ : Tgt m)
    (K : ℝ) (C₁ C : ℝ≥0) : ℝ :=
  let L := (m : ℝ) * (eLpNorm f q (volume.restrict O)).toReal
  let A := L * (2 * C₁ * C)
  A * (2 * A / K) ^ (1 / (p.toReal - 1)) + L * (‖κ‖ₑ * volume O ^ (1 / p.toReal)).toReal

/-- **Step 2 of the proof of Proposition 2.11**, eq. (2.27): for `u ∈ W^{1,p}(O_ε;ℝᵐ)` with
`⨍_{O_ε} u = κ`, `F_ε(u) ≥ K/2 ‖∇u‖ᵖ_{Lᵖ(O_ε)} - C₄`. -/
theorem energy_lower {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOb : Bornology.IsBounded O) {C₁ : ℝ≥0}
    (hPW : CitedPoincareWirtinger (m := m) p O C₁) {Oe : ℝ → Set (Sp N)}
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ ε u, ENNReal.ofReal K * ∫⁻ x in Oe ε, ‖(u : W1p N m p (Oe ε)).grad x‖ₑ ^ p.toReal ≤
      I ε u)
    {f : Sp N → Tgt m} (hf : MemLp f q (volume.restrict O)) {κ : Tgt m}
    {ε : ℝ} (hSo : IsOpen (Oe ε)) (hSO : Oe ε ⊆ O) (hS0 : volume (Oe ε) ≠ 0)
    {C : ℝ≥0} {P : W1p N m p (Oe ε) → W1p N m p O} (hext : IsExtension C P)
    (u : W1p N m p (Oe ε)) (hu : meanOn (Oe ε) u.toFun = κ) :
    ((K / 2 * (eLpNorm u.grad p (volume.restrict (Oe ε))).toReal ^ p.toReal -
        lowerConst p q O f κ K C₁ C : ℝ) : EReal) ≤ energy I f ε u := by
  by_cases hI : I ε u = ⊤
  · rw [energy_eq_top I f hI]; exact le_top
  rw [energy_eq_coe I f hI, EReal.coe_le_coe_iff]
  have hp1' : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1').ne'
  have hpr : 1 < p.toReal := one_lt_toReal_of_lt hp1 hp
  set pr := p.toReal
  set a := (eLpNorm u.grad p (volume.restrict (Oe ε))).toReal with ha
  set b := (eLpNorm u.toFun p (volume.restrict (Oe ε))).toReal with hb
  set L := (m : ℝ) * (eLpNorm f q (volume.restrict O)).toReal with hL
  set c0 := (‖κ‖ₑ * volume O ^ (1 / pr)).toReal with hc0
  set A := L * (2 * C₁ * C) with hA
  have hL0 : 0 ≤ L := by positivity
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hgradfin : eLpNorm u.grad p (volume.restrict (Oe ε)) ≠ ⊤ := u.memLp_grad.2.ne
  have hfunfin : eLpNorm u.toFun p (volume.restrict (Oe ε)) ≠ ⊤ := u.memLp.2.ne
  have hffin : eLpNorm f q (volume.restrict O) ≠ ⊤ := hf.2.ne
  have h2C : 2 * (C₁ : ℝ≥0∞) * C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      ENNReal.coe_ne_top
  have hc0fin : ‖κ‖ₑ * volume O ^ (1 / pr) ≠ ⊤ :=
    ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hOb.measure_lt_top.ne)
  -- (i) `I_ε(u) ≥ K ‖∇u‖ᵖ`
  have hIa : K * a ^ pr ≤ (I ε u).toReal := by
    have h := hcoer ε u
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp, ← ENNReal.ofReal_toReal hgradfin,
      ENNReal.ofReal_rpow_of_nonneg ha0 (by positivity), ← ENNReal.ofReal_mul hK.le] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hI).1 h
  -- (ii) `|∫_{O_ε} f · u| ≤ L ‖u‖_{Lᵖ(O_ε)}`
  have hlin : |lin f (Oe ε) u.toFun| ≤ L * b := by
    have h := enorm_lin_le (p := p) (q := q) (hf.1.mono_measure
      (Measure.restrict_mono hSO le_rfl)) u.memLp.1 (S := Oe ε)
    have h' : ‖lin f (Oe ε) u.toFun‖ₑ ≤
        (m : ℝ≥0) * eLpNorm f q (volume.restrict O) * eLpNorm u.toFun p (volume.restrict (Oe ε)) :=
      h.trans (by gcongr)
    have hfin : (m : ℝ≥0) * eLpNorm f q (volume.restrict O) *
        eLpNorm u.toFun p (volume.restrict (Oe ε)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hffin) hfunfin
    have := ENNReal.toReal_mono hfin h'
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul] at this
    simpa [hL, hb, Real.norm_eq_abs] using this
  -- (iii) `‖u‖_{Lᵖ(O_ε)} ≤ 2 C₁ C ‖∇u‖_{Lᵖ(O_ε)} + c₀`
  have hbnd : b ≤ 2 * C₁ * C * a + c0 := by
    have h := coercive_estimate hp hOb hPW hSo hSO hS0 hext u hu
    have hfin : 2 * (C₁ : ℝ≥0∞) * C * eLpNorm u.grad p (volume.restrict (Oe ε)) +
        ‖κ‖ₑ * volume O ^ (1 / pr) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2C hgradfin, hc0fin⟩
    have := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top h2C hgradfin) hc0fin,
      ENNReal.toReal_mul] at this
    simpa [hb, ha, hc0] using this
  -- (iv) conclusion with the elementary coercivity inequality
  have hcb := coercive_bound hK (mul_nonneg hL0 (by positivity) : 0 ≤ A) hpr ha0
  have hlow : lowerConst p q O f κ K C₁ C = A * (2 * A / K) ^ (1 / (pr - 1)) + L * c0 := rfl
  rw [hlow]
  have : L * b ≤ A * a + L * c0 := by
    calc L * b ≤ L * (2 * C₁ * C * a + c0) := mul_le_mul_of_nonneg_left hbnd hL0
      _ = A * a + L * c0 := by rw [hA]; ring
  have h3 := le_abs_self (lin f (Oe ε) u.toFun)
  linarith

/-- **Step 4 of the proof of Proposition 2.11 (compactness)**: a sequence `uₙ ∈ W^{1,p}(O_{εₙ};ℝᵐ)`
with `⨍_{O_{εₙ}} uₙ = κ` and bounded energies `F_{εₙ}(uₙ) ≤ M` has a subsequence converging in
`Lᵖ(O_{εₙ},O)` to some `ū ∈ W^{1,p}(O;ℝᵐ)`. -/
theorem exists_subseq_of_energy_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p]
    (hp : p ≠ ⊤) (hp1 : 1 < p) {O : Set (Sp N)} (hOb : Bornology.IsBounded O) {C₁ : ℝ≥0}
    (hPW : CitedPoincareWirtinger (m := m) p O C₁) (hR : CitedRellich (m := m) p O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ ε u, ENNReal.ofReal K * ∫⁻ x in Oe ε, ‖(u : W1p N m p (Oe ε)).grad x‖ₑ ^ p.toReal ≤
      I ε u)
    {f : Sp N → Tgt m} (hf : MemLp f q (volume.restrict O)) {κ : Tgt m}
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n) (hvol : ∀ n, volume (Oe (ε n)) ≠ 0)
    (u : ∀ n, W1p N m p (Oe (ε n))) (hu : ∀ n, meanOn (Oe (ε n)) (u n).toFun = κ)
    (M : ℝ) (hM : ∀ n, energy I f (ε n) (u n) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ū : W1p N m p O,
      Tendsto (fun n => eLpNorm ((u (φ n)).toFun - ū.toFun) p
        (volume.restrict (Oe (ε (φ n))))) atTop (𝓝 0) := by
  have hC2' := hC2
  obtain ⟨C, hC, c, hc, hP⟩ := hC2
  choose P hP using fun n => hP (ε n) (hεpos n)
  have hpr : 1 < p.toReal := one_lt_toReal_of_lt hp1 hp
  set Cst := lowerConst p q O f κ K C₁ C
  set R := 2 * (M + Cst) / K
  set X := ENNReal.ofReal (R ^ (1 / p.toReal))
  -- the gradients are bounded by `X`
  have hgrad : ∀ n, eLpNorm (u n).grad p (volume.restrict (Oe (ε n))) ≤ X := by
    intro n
    have h := (energy_lower hp hp1 hOb hPW I hK hcoer hf (hOeo _) (hsub _) (hvol n) (hP n).1
      (u n) (hu n)).trans (hM n)
    rw [EReal.coe_le_coe_iff] at h
    set a := (eLpNorm (u n).grad p (volume.restrict (Oe (ε n)))).toReal
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have haR : a ^ p.toReal ≤ R := by
      rw [le_div_iff₀ hK]; linarith
    have haR' : a ≤ R ^ (1 / p.toReal) := by
      have h1 : a = (a ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul ha0, mul_one_div_cancel (by linarith : p.toReal ≠ 0), Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg ha0 _) haR (by positivity)
    rw [← ENNReal.ofReal_toReal (u n).memLp_grad.2.ne]
    exact ENNReal.ofReal_le_ofReal haR'
  -- the functions are bounded by `2 C₁ C X + |κ| 𝓛ᴺ(O)^{1/p}`
  set Y := 2 * (C₁ : ℝ≥0∞) * C * X + ‖κ‖ₑ * volume O ^ (1 / p.toReal)
  have hfun : ∀ n, eLpNorm (u n).toFun p (volume.restrict (Oe (ε n))) ≤ Y := by
    intro n
    exact (coercive_estimate hp hOb hPW (hOeo _) (hsub _) (hvol n) (hP n).1 (u n) (hu n)).trans
      (add_le_add_left (mul_le_mul' le_rfl (hgrad n)) _)
  have hXt : X < ⊤ := ENNReal.ofReal_lt_top
  have hYt : Y < ⊤ := by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp [ENNReal.mul_lt_top]) hXt, ?_⟩
    exact ENNReal.mul_lt_top (by simp)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hOb.measure_lt_top.ne)
  exact compactness hsub hC2' hR ε hεpos u
    ⟨max X Y, max_lt hXt hYt, fun n => ⟨(hfun n).trans (le_max_right _ _),
      (hgrad n).trans (le_max_left _ _)⟩⟩

/-- **Step 4 of the proof of Proposition 2.11 (identification of the limit)**: if
`u_{φ(n)} → ū` in `Lᵖ(O_{ε_{φ(n)}},O)`, `⨍_{O_{εₙ}} uₙ = κ` and eventually
`F_{ε_{φ(n)}}(u_{φ(n)}) ≤ cₙ` with `cₙ → c`, then `⨍_O ū = κ` and `F(ū) ≤ c`. -/
theorem identify_limit {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p]
    {O : Set (Sp N)} (hOfin : volume O ≠ ⊤) (hOpos : volume O ≠ 0)
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞)
    (hΓ : GammaConvergesOe I Ilim)
    {f : Sp N → Tgt m} (hf : MemLp f q (volume.restrict O)) {κ : Tgt m}
    (ε : ℕ → ℝ) (hεa : StrictAnti ε) (hεpos : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (u : ∀ n, W1p N m p (Oe (ε n))) (hu : ∀ n, meanOn (Oe (ε n)) (u n).toFun = κ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (ū : W1p N m p O)
    (hconv : Tendsto (fun n => eLpNorm ((u (φ n)).toFun - ū.toFun) p
      (volume.restrict (Oe (ε (φ n))))) atTop (𝓝 0))
    (c : ℕ → ℝ) {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hE : ∀ᶠ n in atTop, energy I f (ε (φ n)) (u (φ n)) ≤ c n) :
    meanOn O ū.toFun = κ ∧ energyLim Ilim ϱ f ū ≤ c₀ := by
  have hεφ : Tendsto (fun n => ε (φ n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hεpos _⟩
  -- the mean value
  have hmean : meanOn O ū.toFun = κ := by
    have h := tendsto_meanOn' (q := q) hOfin hOpos hsub hD hεφ (u := fun n => (u (φ n)).toFun)
      (fun n => (u (φ n)).memLp) ū.memLp hconv
    simp only [hu] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨hmean, ?_⟩
  -- the linear terms converge
  set ln : ℕ → ℝ := fun n => lin f (Oe (ε (φ n))) (u (φ n)).toFun
  have hln : Tendsto ln atTop (𝓝 (ϱ * lin f O ū.toFun)) :=
    tendsto_lin' (q := q) hsub hD hεφ hf (u := fun n => (u (φ n)).toFun)
      (fun n => (u (φ n)).memLp) ū.memLp hconv
  -- `I_{ε_{φ(n)}}(u_{φ(n)}) ≤ cₙ + ∫ f · u_{φ(n)}` eventually
  have hI : ∀ᶠ n in atTop, I (ε (φ n)) (u (φ n)) ≠ ⊤ ∧
      (I (ε (φ n)) (u (φ n))).toReal ≤ c n + ln n := by
    filter_upwards [hE] with n hn
    have hIt : I (ε (φ n)) (u (φ n)) ≠ ⊤ := by
      intro h
      rw [energy_eq_top I f h] at hn
      exact absurd hn (by simp)
    refine ⟨hIt, ?_⟩
    rw [energy_eq_coe I f hIt, EReal.coe_le_coe_iff] at hn
    simp only [ln]; linarith
  set X := c₀ + ϱ * lin f O ū.toFun
  have hX : Tendsto (fun n => c n + ln n) atTop (𝓝 X) := hc.add hln
  have hX0 : 0 ≤ X := ge_of_tendsto hX (hI.mono fun n hn => ENNReal.toReal_nonneg.trans hn.2)
  -- `I_lim(ū) ≤ liminf I_{ε_{φ(n)}}(u_{φ(n)}) ≤ X`
  have hliminf := le_liminf_of_seq hsub I Ilim (fun v => (hΓ v).1) (fun n => ε (φ n))
    (hεa.comp_strictMono hφ) (fun n => hεpos _) (hε0.comp hφ.tendsto_atTop)
    (fun n => u (φ n)) ū hconv
  have hle : Ilim ū ≤ ENNReal.ofReal X := by
    refine hliminf.trans ?_
    have hlim : Tendsto (fun n => ENNReal.ofReal (c n + ln n)) atTop (𝓝 (ENNReal.ofReal X)) :=
      (ENNReal.continuous_ofReal.tendsto X).comp hX
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf (hI.mono fun n hn => ?_)
    rw [← ENNReal.ofReal_toReal hn.1]
    exact ENNReal.ofReal_le_ofReal hn.2
  have hIt : Ilim ū ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hle' : (Ilim ū).toReal ≤ X := ENNReal.toReal_le_of_le_ofReal hX0 hle
  rw [energyLim, ← EReal.coe_ennreal_toReal hIt, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

/-- Under `(C₁^ω)`, `𝓛ᴺ(O_ε) > 0` for `ε` small enough. -/
theorem eventually_volume_ne_zero {O : Set (Sp N)} (hOfin : volume O ≠ ⊤) (hOpos : volume O ≠ 0)
    {Oe : ℝ → Set (Sp N)} {ϱ : ℝ} (hD : HasDensity O Oe ϱ) :
    ∀ᶠ ε in 𝓝[>] 0, volume (Oe ε) ≠ 0 := by
  have hint : IntegrableOn (fun _ : Sp N => (1 : ℝ)) O :=
    integrableOn_const hOfin
  have h := hD.2.2 _ hint
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  have hpos : 0 < ϱ * volume.real O :=
    mul_pos hD.1 (ENNReal.toReal_pos hOpos hOfin)
  filter_upwards [(tendsto_order.1 h).1 0 hpos] with ε hε hz
  rw [measureReal_def, hz, ENNReal.toReal_zero] at hε
  exact lt_irrefl _ hε

/-- From `∃ᶠ ε in 𝓝[>] 0, P ε`, a strictly decreasing sequence `εₙ → 0` with `P εₙ`. -/
theorem exists_seq_of_frequently {P : ℝ → Prop} (h : ∃ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ ε : ℕ → ℝ, StrictAnti ε ∧ (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n, P (ε n) := by
  have hex : ∀ δ : ℝ, ∃ e : ℝ, 0 < δ → 0 < e ∧ e < δ ∧ P e := by
    intro δ
    by_cases hδ : 0 < δ
    · obtain ⟨e, hPe, he⟩ := (h.and_eventually (Ioo_mem_nhdsGT hδ)).exists
      exact ⟨e, fun _ => ⟨he.1, he.2, hPe⟩⟩
    · exact ⟨0, fun h' => absurd h' hδ⟩
  choose g hg using hex
  let e : ℕ → ℝ := fun n => Nat.rec (g 1) (fun k ek => g (min ek (1 / ((k : ℝ) + 2)))) n
  have he0 : e 0 = g 1 := rfl
  have heS : ∀ k, e (k + 1) = g (min (e k) (1 / ((k : ℝ) + 2))) := fun _ => rfl
  have key : ∀ n, 0 < e n ∧ e n < 1 / ((n : ℝ) + 1) ∧ P (e n) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨h1, h2, h3⟩ := hg 1 one_pos
      exact ⟨by rw [he0]; exact h1, by rw [he0]; simpa using h2, by rw [he0]; exact h3⟩
    | succ k ih =>
      have hm : 0 < min (e k) (1 / ((k : ℝ) + 2)) := lt_min ih.1 (by positivity)
      obtain ⟨h1, h2, h3⟩ := hg _ hm
      refine ⟨by rw [heS]; exact h1, ?_, by rw [heS]; exact h3⟩
      rw [heS]
      calc _ < _ := h2
        _ ≤ 1 / ((k : ℝ) + 2) := min_le_right _ _
        _ = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
  refine ⟨e, strictAnti_nat_of_succ_lt fun k => ?_, fun n => (key n).1, ?_, fun n => (key n).2.2⟩
  · have hm : 0 < min (e k) (1 / ((k : ℝ) + 2)) := lt_min (key k).1 (by positivity)
    rw [heS]
    exact ((hg _ hm).2.1).trans_le (min_le_left _ _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (key n).1.le) (fun n => (key n).2.1.le)

/-- `‖c‖_{Lᵖ(S)} ≤ |c| 𝓛ᴺ(O)^{1/p}` for `S ⊆ O`. -/
theorem eLpNorm_const_le_of_subset {p : ℝ≥0∞} (hp0 : p ≠ 0) {S O : Set (Sp N)} (hSO : S ⊆ O)
    (c : Tgt m) :
    eLpNorm (fun _ : Sp N => c) p (volume.restrict S) ≤ ‖c‖ₑ * volume O ^ (1 / p.toReal) := by
  by_cases h0 : volume.restrict S = 0
  · rw [h0, eLpNorm_measure_zero]; exact bot_le
  rw [eLpNorm_const c hp0 h0, Measure.restrict_apply_univ]
  gcongr

/-- **Proposition 2.11** (`Prop-Gamma-Cvg-Cvg-infimum`): under `(A₂)`, `(A₃)`, `(C₁^ω)`, `(C₂^ω)`,
`lim_{ε→0} θ_ε = θ`, where
`θ_ε = inf { I_ε(u) - ∫_{O_ε} f · u : ⨍_{O_ε} u = κ }` and
`θ = inf { I_lim(u) - ϱ ∫_O f · u : ⨍_O u = κ }`. -/
theorem tendsto_thetaE {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate q p] (hp : p ≠ ⊤)
    (hp1 : 1 < p) {O : Set (Sp N)} (hOb : Bornology.IsBounded O) (hOpos : volume O ≠ 0)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hD : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    {C₁ : ℝ≥0} (hPW : CitedPoincareWirtinger (m := m) p O C₁) (hR : CitedRellich (m := m) p O)
    (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞) (Ilim : W1p N m p O → ℝ≥0∞) {K : ℝ} (hK : 0 < K)
    (hcoer : ∀ ε u, ENNReal.ofReal K * ∫⁻ x in Oe ε, ‖(u : W1p N m p (Oe ε)).grad x‖ₑ ^ p.toReal ≤
      I ε u)
    (hIgrad : ∀ ε (u v : W1p N m p (Oe ε)), u.grad =ᵐ[volume.restrict (Oe ε)] v.grad →
      I ε u = I ε v)
    (hΓ : GammaConvergesOe I Ilim) {f : Sp N → Tgt m} (hf : MemLp f q (volume.restrict O))
    (κ : Tgt m) :
    Tendsto (thetaE I f κ) (𝓝[>] 0) (𝓝 (theta Ilim ϱ f κ)) := by
  have hOfin : volume O ≠ ⊤ := hOb.measure_lt_top.ne
  have hp1' : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1').ne'
  have hvol := eventually_volume_ne_zero hOfin hOpos hD
  have hOeb : ∀ ε, Bornology.IsBounded (Oe ε) := fun ε => hOb.subset (hsub ε)
  have hOet : ∀ ε, volume (Oe ε) ≠ ⊤ := fun ε => (hOeb ε).measure_lt_top.ne
  rw [tendsto_order]
  constructor
  · ------------------------------------------------------------------
    -- Step 4: `θ ≤ liminf θ_ε`
    intro a ha
    obtain ⟨b, hab, hbθ⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    by_contra hne
    rw [not_eventually] at hne
    have hfr : ∃ᶠ ε in 𝓝[>] 0, thetaE I f κ ε ≤ a ∧ volume (Oe ε) ≠ 0 :=
      (hne.mono fun ε h => not_lt.1 h).and_eventually hvol
    obtain ⟨ε, hεa, hεpos, hε0, hεP⟩ := exists_seq_of_frequently hfr
    have hex : ∀ n, ∃ u : W1p N m p (Oe (ε n)),
        meanOn (Oe (ε n)) u.toFun = κ ∧ energy I f (ε n) u < b := by
      intro n
      have h := lt_of_le_of_lt (hεP n).1 hab
      simp only [thetaE, iInf_lt_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact ⟨u, hu, h⟩
    choose u hu hub using hex
    obtain ⟨φ, hφ, ū, hconv⟩ := exists_subseq_of_energy_le hp hp1 hOb hPW hR hOeo hsub hC2 I hK
      hcoer hf ε hεpos (fun n => (hεP n).2) u hu b (fun n => (hub n).le)
    obtain ⟨hmean, hE⟩ := identify_limit hOfin hOpos hsub hD I Ilim hΓ hf ε hεa hεpos hε0 u hu
      φ hφ ū hconv (fun _ => b) tendsto_const_nhds
      (Eventually.of_forall fun n => (hub (φ n)).le)
    have : theta Ilim ϱ f κ ≤ b := (iInf₂_le ū hmean).trans hE
    exact absurd hbθ (not_lt.2 this)
  · ------------------------------------------------------------------
    -- Step 3: `limsup θ_ε ≤ θ`
    intro a ha
    have h := ha
    simp only [theta, iInf_lt_iff] at h
    obtain ⟨u, hu, hua⟩ := h
    have hIu : Ilim u ≠ ⊤ := by
      intro h; rw [energyLim, h, EReal.coe_ennreal_top, EReal.top_sub_coe] at hua
      exact absurd hua (not_lt.2 le_top)
    obtain ⟨b, hub, hba⟩ := EReal.lt_iff_exists_real_btwn.1 hua
    set r := (Ilim u).toReal - ϱ * lin f O u.toFun with hr
    have hFr : energyLim Ilim ϱ f u = (r : EReal) := by
      rw [energyLim, ← EReal.coe_ennreal_toReal hIu, ← EReal.coe_sub]
    rw [hFr, EReal.coe_lt_coe_iff] at hub
    set δ := (b - r) / 3 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    -- a recovery family
    have hlt : GammaLimsupOe I u < Ilim u + ENNReal.ofReal δ :=
      lt_of_le_of_lt (hΓ u).2 (ENNReal.lt_add_right hIu (by simpa using hδ0))
    simp only [GammaLimsupOe, iInf_lt_iff] at hlt
    obtain ⟨v, hv, hvlim⟩ := hlt
    have hvev : ∀ᶠ ε in 𝓝[>] 0, I ε (v ε) < Ilim u + ENNReal.ofReal δ :=
      eventually_lt_of_limsup_lt hvlim
    -- the shifts `κ_ε = κ - ⨍_{O_ε} v_ε → 0`
    have hmv : Tendsto (fun ε => meanOn (Oe ε) (v ε).toFun) (𝓝[>] 0) (𝓝 κ) := by
      have := tendsto_meanOn' (q := q) hOfin hOpos hsub hD tendsto_id
        (u := fun ε => (v ε).toFun) (fun ε => (v ε).memLp) u.memLp hv
      rwa [hu] at this
    set κe : ℝ → Tgt m := fun ε => κ - meanOn (Oe ε) (v ε).toFun with hκe
    have hκe0 : Tendsto κe (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_const_nhds (x := κ)).sub hmv
      rwa [sub_self] at this
    set w : ∀ ε, W1p N m p (Oe ε) := fun ε => W1p.addConst (hOeo ε) (hOeb ε) (v ε) (κe ε)
      with hw
    -- `w_ε → u` in `Lᵖ(O_ε,O)`
    have hwconv : Tendsto (fun ε => eLpNorm ((w ε).toFun - u.toFun) p (volume.restrict (Oe ε)))
        (𝓝[>] 0) (𝓝 0) := by
      have hbd : ∀ ε, eLpNorm ((w ε).toFun - u.toFun) p (volume.restrict (Oe ε)) ≤
          eLpNorm ((v ε).toFun - u.toFun) p (volume.restrict (Oe ε)) +
            ‖κe ε‖ₑ * volume O ^ (1 / p.toReal) := by
        intro ε
        have heq : (w ε).toFun - u.toFun = ((v ε).toFun - u.toFun) + fun _ => κe ε := by
          rw [hw, W1p.addConst_toFun]; abel
        rw [heq]
        refine (eLpNorm_add_le ((v ε).memLp.1.sub
          (u.memLp.1.mono_measure (Measure.restrict_mono (hsub ε) le_rfl)))
          aestronglyMeasurable_const hp1').trans ?_
        gcongr
        exact eLpNorm_const_le_of_subset hp0 (hsub ε) _
      have h2 : Tendsto (fun ε => ‖κe ε‖ₑ * volume O ^ (1 / p.toReal)) (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun ε => ‖κe ε‖ₑ) (𝓝[>] 0) (𝓝 0) := by
          have := (continuous_enorm.tendsto (0 : Tgt m)).comp hκe0
          rw [enorm_zero] at this; exact this
        have := ENNReal.Tendsto.mul_const (b := volume O ^ (1 / p.toReal)) h3 (Or.inr
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hOfin))
        rw [zero_mul] at this; exact this
      have := (hv.add h2)
      rw [add_zero] at this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
        (fun _ => bot_le) hbd
    -- the linear terms converge
    have hlin := tendsto_lin' (q := q) hsub hD tendsto_id hf (u := fun ε => (w ε).toFun)
      (fun ε => (w ε).memLp) u.memLp hwconv
    have hlinev : ∀ᶠ ε in 𝓝[>] 0, ϱ * lin f O u.toFun - δ < lin f (Oe ε) (w ε).toFun :=
      (tendsto_order.1 hlin).1 _ (by linarith)
    filter_upwards [hvol, hvev, hlinev] with ε hε0 hεI hεl
    -- `w_ε` is admissible
    have hmean : meanOn (Oe ε) (w ε).toFun = κ := by
      have : IsFiniteMeasure (volume.restrict (Oe ε)) := ⟨by simpa using (hOet ε).lt_top⟩
      rw [hw, W1p.addConst_toFun, meanOn_add_const hε0 (hOet ε)
        ((v ε).memLp.integrable hp1')]
      simp [hκe]
    have hIw : I ε (w ε) = I ε (v ε) :=
      hIgrad ε _ _ (by rw [hw, W1p.addConst_grad])
    have hIvt : I ε (v ε) ≠ ⊤ :=
      (hεI.trans (ENNReal.add_lt_top.2 ⟨hIu.lt_top, ENNReal.ofReal_lt_top⟩)).ne
    have hIr : (I ε (v ε)).toReal < (Ilim u).toReal + δ := by
      have := (ENNReal.toReal_lt_toReal hIvt
        (ENNReal.add_ne_top.2 ⟨hIu, ENNReal.ofReal_ne_top⟩)).2 hεI
      rwa [ENNReal.toReal_add hIu ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ0.le] at this
    calc thetaE I f κ ε ≤ energy I f ε (w ε) := iInf₂_le (w ε) hmean
      _ = (((I ε (v ε)).toReal - lin f (Oe ε) (w ε).toFun : ℝ) : EReal) := by
          rw [energy_eq_coe I f (hIw ▸ hIvt), hIw]
      _ < b := by rw [EReal.coe_lt_coe_iff]; linarith
      _ < a := hba

end StochHomog
