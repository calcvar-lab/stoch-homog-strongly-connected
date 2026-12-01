import StochHomog.StrongConnectedness
import Homogenization.Subadditive

/-!
# Compactness and the Poincaré inequality in perforated cubes (§2.2 of the paper)

* Theorem `Th-Compactness-wrt-LpO-Oeps-cvg` (Theorem 2.7), from the Rellich–Kondrachov theorem,
  which is taken as the explicit hypothesis `CitedRellich` (as in the paper, where it is quoted).
* Lemma `Lemma-Poincare-Perforated` (Lemma 2.8), from the Poincaré inequality in a cube for
  functions of `W^{1,p}_0`, which is taken as the explicit hypothesis `PoincareCube`. Its
  constant `K` replaces the constant `1` of (2.11), which depends on the norms used on `ℝᴺ`
  and `ℝᵐ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `‖f‖_{Lᵖ(μ)}ᵖ = ∫ ‖f‖ᵖ dμ`. -/
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : α → E) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, one_div, ENNReal.rpow_inv_rpow hq]

/-! ### Theorem 2.7 -/

/-- **Cited result: the Rellich–Kondrachov theorem** on `O`: every bounded sequence of
`W^{1,p}(O;ℝᵐ)` has a subsequence converging in `Lᵖ(O;ℝᵐ)` to an element of `W^{1,p}(O;ℝᵐ)`. -/
def CitedRellich (p : ℝ≥0∞) (O : Set (Sp N)) : Prop :=
  ∀ u : ℕ → W1p N m p O, (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n,
      eLpNorm (u n).toFun p (volume.restrict O) ≤ M ∧
        eLpNorm (u n).grad p (volume.restrict O) ≤ M) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : W1p N m p O,
      Tendsto (fun n => eLpNorm ((u (φ n)).toFun - v.toFun) p (volume.restrict O)) atTop (𝓝 0)

/-- **Theorem 2.7** (`Th-Compactness-wrt-LpO-Oeps-cvg`): if `(C₂^ω)` holds and `{u_{εₙ}}` is
bounded in `W^{1,p}(O_{εₙ};ℝᵐ)`, then, up to a subsequence, `u_{εₙ} → u` in `Lᵖ(O_{εₙ}, O)` for some
`u ∈ W^{1,p}(O;ℝᵐ)`. (Only the extension property of `(C₂^ω)` is used.) -/
theorem compactness {p : ℝ≥0∞} {O : Set (Sp N)} {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O)
    (hC2 : HasLocalExtension (m := m) p O Oe hsub) (hR : CitedRellich (m := m) p O)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (u : ∀ n, W1p N m p (Oe (ε n)))
    (hbd : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n,
      eLpNorm (u n).toFun p (volume.restrict (Oe (ε n))) ≤ M ∧
        eLpNorm (u n).grad p (volume.restrict (Oe (ε n))) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : W1p N m p O,
      Tendsto (fun n => eLpNorm ((u (φ n)).toFun - v.toFun) p
        (volume.restrict (Oe (ε (φ n))))) atTop (𝓝 0) := by
  obtain ⟨C, -, c, -, hP⟩ := hC2
  choose P hP using fun n => hP (ε n) (hε n)
  obtain ⟨M, hM, hMn⟩ := hbd
  -- the extensions `û_n = P_{εₙ}(u_n)` are bounded in `W^{1,p}(O;ℝᵐ)`
  obtain ⟨φ, hφ, v, hv⟩ := hR (fun n => P n (u n)) ⟨C * M, ENNReal.mul_lt_top (by simp) hM,
    fun n => ⟨((hP n).1.bound (u n)).trans (by gcongr; exact (hMn n).1),
      ((hP n).1.bound_grad (u n)).trans (by gcongr; exact (hMn n).2)⟩⟩
  refine ⟨φ, hφ, v, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => bot_le) fun n => ?_⟩
  -- `‖u_n - v‖_{Lᵖ(O_{εₙ})} = ‖û_n - v‖_{Lᵖ(O_{εₙ})} ≤ ‖û_n - v‖_{Lᵖ(O)}`
  have heq : (u (φ n)).toFun - v.toFun =ᵐ[volume.restrict (Oe (ε (φ n)))]
      (P (φ n) (u (φ n))).toFun - v.toFun := by
    filter_upwards [(hP (φ n)).1.eq_on (u (φ n))] with x hx
    simp [hx]
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (hsub _) le_rfl)

/-! ### Lemma 2.8 -/

/-- **Cited result: the Poincaré inequality in a cube**, with constant `K`:
`∫ |w|ᵖ ≤ K rᵖ ∫ |∇w|ᵖ` for `w ∈ W^{1,p}_0(Q_r(y₀);ℝᵐ)`, eq. (2.11). -/
def PoincareCube (p : ℝ≥0∞) (K : ℝ≥0∞) : Prop :=
  ∀ (r : ℝ) (y₀ : Sp N) (w : (Sp N → Tgt m) × (Sp N → Mat m N)), w ∈ W1p0 p (cube r y₀) →
    ∫⁻ y, ‖w.1 y‖ₑ ^ p.toReal ≤ K * ENNReal.ofReal r ^ p.toReal * ∫⁻ y, ‖w.2 y‖ₑ ^ p.toReal

/-- **Lemma 2.8** (`Lemma-Poincare-Perforated`), for one scale `ε`: if `P_ε` is an extension
operator with constant `C` which is local with constant `c`, then for every cube `Q = Q_ρ(x₀) ⊂ O`
and every `w ∈ W^{1,p}_0(Q;ℝᵐ)`,
`∫_{O_ε ∩ Q} |w|ᵖ ≤ K Cᵖ (ρ + 2cε)ᵖ ∫_{O_ε ∩ Q} |∇w|ᵖ`. -/
theorem poincare_perforated {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {O : Set (Sp N)}
    (hO : IsOpen O)
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {K : ℝ≥0∞}
    (hK : PoincareCube (N := N) (m := m) p K) (C : ℝ≥0) (c ε : ℝ)
    (hOe : MeasurableSet (Oe ε))
    (P : W1p N m p (Oe ε) → W1p N m p O) (hext : IsExtension C P)
    {ρ : ℝ} {x₀ : Sp N} (_hQ : cube ρ x₀ ⊆ O)
    (w : (Sp N → Tgt m) × (Sp N → Mat m N)) (hw : w ∈ W1p0ae p (cube ρ x₀))
    (hloc : (O.indicator (P ((W1p.ofW1p0 O w hw).restrict (hsub ε))).toFun,
      O.indicator (P ((W1p.ofW1p0 O w hw).restrict (hsub ε))).grad) ∈
        W1p0ae p (cube (ρ + 2 * c * ε) x₀)) :
    ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ p.toReal ≤
      K * ENNReal.ofReal (ρ + 2 * c * ε) ^ p.toReal * (C : ℝ≥0∞) ^ p.toReal *
        ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.2 y‖ₑ ^ p.toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set q := p.toReal
  set v := (W1p.ofW1p0 O w hw).restrict (hsub ε)
  set Pv := P v
  -- (a) `P(w) = w` on `O_ε`
  have h1 : ∀ᵐ y ∂(volume.restrict (Oe ε)), O.indicator Pv.toFun y = w.1 y := by
    filter_upwards [hext.eq_on v, ae_restrict_mem hOe] with y hy hyO
    rw [indicator_of_mem (hsub ε hyO)]
    exact hy
  -- (b) `∫_{O_ε ∩ Q} |w|ᵖ ≤ ∫_{ℝᴺ} |ŵ|ᵖ`
  have hA : ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ q ≤ ∫⁻ y, ‖O.indicator Pv.toFun y‖ₑ ^ q := by
    calc ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ q ≤ ∫⁻ y in Oe ε, ‖w.1 y‖ₑ ^ q :=
          lintegral_mono_set inter_subset_left
      _ = ∫⁻ y in Oe ε, ‖O.indicator Pv.toFun y‖ₑ ^ q :=
          lintegral_congr_ae (h1.mono fun y hy => by simp only [hy])
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- (c) Poincaré in the cube `Q_{ρ+2cε}(x₀)`, applied to the representative `𝟙_{Q'} ŵ` of `ŵ`
  obtain ⟨hloc', hlocae⟩ := W1p0ae.indicator_mem hloc
  have hB : ∫⁻ y, ‖O.indicator Pv.toFun y‖ₑ ^ q ≤
      K * ENNReal.ofReal (ρ + 2 * c * ε) ^ q * ∫⁻ y, ‖O.indicator Pv.grad y‖ₑ ^ q := by
    have h := hK _ _ _ hloc'
    calc ∫⁻ y, ‖O.indicator Pv.toFun y‖ₑ ^ q
        = ∫⁻ y, ‖(cube (ρ + 2 * c * ε) x₀).indicator (O.indicator Pv.toFun) y‖ₑ ^ q :=
          (lintegral_congr_ae (hlocae.mono fun y hy => by simp only [hy])).symm
      _ ≤ _ := h
  -- (d) `∫_{ℝᴺ} |∇ŵ|ᵖ = ∫_O |∇P(w)|ᵖ ≤ Cᵖ ∫_{O_ε} |∇w|ᵖ`
  have hind : ∫⁻ y, ‖O.indicator Pv.grad y‖ₑ ^ q = ∫⁻ y in O, ‖Pv.grad y‖ₑ ^ q := by
    have hOm : MeasurableSet O := hO.measurableSet
    rw [← lintegral_indicator hOm]
    congr 1; funext y
    by_cases hy : y ∈ O
    · simp [hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      have h0 : ‖(0 : Mat m N)‖ₑ = 0 := by rw [enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero]
      exact (congrArg (· ^ q) h0).trans (ENNReal.zero_rpow_of_pos hq)
  have hD : ∫⁻ y in O, ‖Pv.grad y‖ₑ ^ q ≤ (C : ℝ≥0∞) ^ q * ∫⁻ y in Oe ε, ‖w.2 y‖ₑ ^ q := by
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp, ← eLpNorm_rpow_eq_lintegral hp0 hp,
      ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact ENNReal.rpow_le_rpow (hext.bound_grad v) hq.le
  -- (e) `∇w = 0` outside `Q`
  have hE : ∫⁻ y in Oe ε, ‖w.2 y‖ₑ ^ q = ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.2 y‖ₑ ^ q := by
    have hz := W1p0.ae_grad_eq_zero_off (isOpen_cube ρ x₀) (volume_frontier_cube ρ x₀)
      (W1p0ae.indicator_mem hw).1
    have hdiff : ∫⁻ y in Oe ε \ cube ρ x₀, ‖w.2 y‖ₑ ^ q = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (hOe.diff (isOpen_cube ρ x₀).measurableSet)]
      filter_upwards [hz] with y hy hyD
      rw [hy hyD.2]
      have h0 : ‖(0 : Mat m N)‖ₑ = 0 := by rw [enorm_eq_nnnorm, nnnorm_zero, ENNReal.coe_zero]
      exact (congrArg (· ^ q) h0).trans (ENNReal.zero_rpow_of_pos hq)
    rw [← lintegral_inter_add_sdiff _ (Oe ε) (isOpen_cube ρ x₀).measurableSet, hdiff, add_zero]
  calc ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ q
      ≤ K * ENNReal.ofReal (ρ + 2 * c * ε) ^ q * ∫⁻ y, ‖O.indicator Pv.grad y‖ₑ ^ q :=
        hA.trans hB
    _ ≤ K * ENNReal.ofReal (ρ + 2 * c * ε) ^ q *
          ((C : ℝ≥0∞) ^ q * ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.2 y‖ₑ ^ q) := by
        rw [hind, ← hE]; gcongr
    _ = _ := by ring

/-- **Lemma 2.8** (`Lemma-Poincare-Perforated`): if `(C₂^ω)` holds, with constants `C` and `c`,
then for every `ε > 0`, every cube `Q = Q_ρ(x₀) ⊂ O` and every `w ∈ W^{1,p}_0(Q;ℝᵐ)`,
`∫_{O_ε ∩ Q} |w|ᵖ ≤ K Cᵖ (ρ + 2cε)ᵖ ∫_{O_ε ∩ Q} |∇w|ᵖ`, eq. (2.10). -/
theorem poincare_perforated_of_C2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {O : Set (Sp N)}
    (hO : IsOpen O) {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O)
    (hOe : ∀ ε, MeasurableSet (Oe ε)) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    {K : ℝ≥0∞} (hK : PoincareCube (N := N) (m := m) p K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ ε : ℝ, 0 < ε → ∀ (ρ : ℝ) (x₀ : Sp N),
      cube ρ x₀ ⊆ O → ∀ w : (Sp N → Tgt m) × (Sp N → Mat m N), w ∈ W1p0ae p (cube ρ x₀) →
        ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ p.toReal ≤
          K * ENNReal.ofReal (ρ + 2 * c * ε) ^ p.toReal * (C : ℝ≥0∞) ^ p.toReal *
            ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.2 y‖ₑ ^ p.toReal := by
  obtain ⟨C, hC, c, hc, hP⟩ := hC2
  refine ⟨C, hC, c, hc, fun ε hε ρ x₀ hQ w hw => ?_⟩
  obtain ⟨P, hext, hloc⟩ := hP ε hε
  exact poincare_perforated hp hO hsub hK C c ε (hOe ε) P hext hQ w hw (hloc ρ x₀ hQ w hw)

end StochHomog
