import StochHomog.Gluing
import StochHomog.PoincareOne
import Homogenization.Vitali
import Homogenization.GammaConvergence

/-!
# Proposition 3.2: the `Γ(Lᵖ(O_ε,O))`-limsup inequality

Formalization of Proposition `MainResult-Prop2` (Proposition 3.2), for a fixed realization `ω`:
under (C₂)–(C₄),
`(Γ(Lᵖ(O_ε,O))-limsup_{ε→0} I_ε)(u) ≤ ∫_O limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[W_ε;O_ε](x,∇u(x)) dx`.

* Step 2 (`gammaLimsup_le_vitaliEnv`): `Γ-limsup I_ε(u) ≤ m̄^{ω,*}_u(O)`.
  The competitors of the paper are glued on a countable Vitali family; here they are glued on a
  finite truncation of the family, the remaining cubes carrying an energy
  `≤ ∫ β(1+|∇u|ᵖ)` as small as we wish (the competitor equals `u` there). This gives the same
  estimates (4.26)–(4.31) and avoids proving that the infinite sum lies in `W^{1,p}(O_ε)`.
* Step 3: the Vitali envelope is controlled by the density of `m̄^ω_u` (library
  `Homogenization`, `vitaliEnvelopeUpper`, which proves the inequality half of Theorem A.9).
* Step 4: `limsup_mbar_ratio_le` (file `Prop32Cutoff`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `∫_O β(1+|∇u|ᵖ) < ∞`. -/
theorem lintegral_growth_lt_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (hp0 : p ≠ 0) {O : Set (Sp N)}
    (hOb : Bornology.IsBounded O) (u : W1p N m p O) (β : ℝ) :
    ∫⁻ y in O, ENNReal.ofReal β * (1 + ‖u.grad y‖ₑ ^ p.toReal) < ⊤ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' aemeasurable_const,
    setLIntegral_const, one_mul, ← eLpNorm_rpow_eq_lintegral hp0 hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hOb.measure_lt_top,
    ENNReal.rpow_lt_top_of_nonneg hpr.le u.memLp_grad.2.ne⟩)

/-- The pointwise estimate `|∇φ|ᵖ ≤ 2^{p-1}(α⁻¹ W(∇u + ∇φ) + |∇u|ᵖ)` from (C₃). -/
theorem enorm_grad_rpow_le {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 < α)
    {W : Sp N → Mat m N → ℝ≥0∞} (hC3 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p ≤ W x ξ)
    (y : Sp N) (G F : Mat m N) :
    ‖F‖ₑ ^ p ≤ 2 ^ (p - 1) * (ENNReal.ofReal α⁻¹ * W y (G + F) + ‖G‖ₑ ^ p) := by
  have h1 : ‖F‖ₑ ≤ ‖G + F‖ₑ + ‖G‖ₑ := by
    calc ‖F‖ₑ = ‖(G + F) - G‖ₑ := by rw [add_sub_cancel_left]
      _ ≤ ‖G + F‖ₑ + ‖G‖ₑ := enorm_sub_le
  have h2 : ‖G + F‖ₑ ^ p ≤ ENNReal.ofReal α⁻¹ * W y (G + F) := by
    calc ‖G + F‖ₑ ^ p = ENNReal.ofReal α⁻¹ * (ENNReal.ofReal α * ‖G + F‖ₑ ^ p) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le), inv_mul_cancel₀ hα.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC3 y _) (by positivity)
  calc ‖F‖ₑ ^ p ≤ (‖G + F‖ₑ + ‖G‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 (by linarith)
    _ ≤ 2 ^ (p - 1) * (‖G + F‖ₑ ^ p + ‖G‖ₑ ^ p) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ ≤ _ := by gcongr

/-- **Step 2 of the proof of Proposition 3.2 at fixed `δ`**: a family `ε ↦ u^δ_ε ∈ W^{1,p}(O_ε)`
with `‖u^δ_ε - u‖ᵖ_{Lᵖ(O_ε)} ≤ Cᵖ((1+2c)δ)ᵖ M` for `0 < ε ≤ δ` (`M` independent of `δ`), from (4.31),
and `limsup_{ε→0} I_ε(u^δ_ε) ≤ m̄^{ω,*}_u(O) + 3η`, from (4.26)–(4.27). -/
theorem step2_family [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α β : ℝ} (hα : 0 < α)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {C : ℝ≥0} {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ ε : ℝ, 0 < ε → ∀ (ρ : ℝ) (x₀ : Sp N), cube ρ x₀ ⊆ O →
      ∀ w : (Sp N → Tgt m) × (Sp N → Mat m N), w ∈ W1p0ae p (cube ρ x₀) →
        ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.1 y‖ₑ ^ p.toReal ≤
          (C : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal (ρ + 2 * c * ε) ^ p.toReal *
            ∫⁻ y in Oe ε ∩ cube ρ x₀, ‖w.2 y‖ₑ ^ p.toReal)
    (u : W1p N m p O) (hV : vitaliEnv (mbar W Oe u) O ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη0 : η ≠ 0) (hη1 : η ≤ 1) :
    ∃ w : ∀ ε, W1p N m p (Oe ε),
      (∀ ε, 0 < ε → ε ≤ δ →
        eLpNorm ((w ε).toFun - u.toFun) p (volume.restrict (Oe ε)) ^ p.toReal ≤
          (C : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal ((1 + 2 * c) * δ) ^ p.toReal *
            (2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ *
              ((∫⁻ y in O, ENNReal.ofReal β * (1 + ‖u.grad y‖ₑ ^ p.toReal)) + 1) +
              ∫⁻ y in O, ‖u.grad y‖ₑ ^ p.toReal))) ∧
      limsup (fun ε => intEnergy W Oe ε (w ε)) (𝓝[>] 0) ≤
        vitaliEnv (mbar W Oe u) O + 3 * η := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr1 : 1 ≤ p.toReal := one_le_toReal_of_fact hp
  set V := vitaliEnv (mbar W Oe u) O
  set g : Sp N → ℝ≥0∞ := fun y => ENNReal.ofReal β * (1 + ‖u.grad y‖ₑ ^ p.toReal) with hg
  have hgO : ∫⁻ y in O, g y < ⊤ := lintegral_growth_lt_top hp hp0 hOb u β
  -- a near-optimal Vitali family (4.26)
  have hVd : vitaliDelta (mbar W Oe u) δ O ≤ V :=
    le_iSup₂ (f := fun δ (_ : 0 < δ) => vitaliDelta (mbar W Oe u) δ O) δ hδ
  have hVdt : vitaliDelta (mbar W Oe u) δ O ≠ ⊤ := ne_top_of_le_ne_top hV hVd
  obtain ⟨cf, hcf, hcfle⟩ : ∃ cf ∈ VitaliFam δ O,
      ∑' i, mbar W Oe u (cube (cf i).1 (cf i).2) < vitaliDelta (mbar W Oe u) δ O + η := by
    have h := ENNReal.lt_add_right hVdt hη0
    conv_lhs at h => rw [vitaliDelta]
    simp only [iInf_lt_iff] at h
    obtain ⟨cf, hcf, h⟩ := h
    exact ⟨cf, hcf, h⟩
  obtain ⟨hr, hcl, hdisj, hnull⟩ := hcf
  set Q : ℕ → Set (Sp N) := fun i => cube (cf i).1 (cf i).2 with hQ
  have hQo : ∀ i, IsOpen (Q i) := fun i => isOpen_cube _ _
  have hQO : ∀ i, Q i ⊆ O := fun i => subset_closure.trans (hcl i)
  -- the tail of the family carries little energy
  set f : ℕ → ℝ≥0∞ := fun i => ∫⁻ y in Q i, g y
  have hfsum : ∑' i, f i ≤ ∫⁻ y in O, g y := by
    rw [← lintegral_iUnion (fun i => (hQo i).measurableSet) hdisj]
    exact lintegral_mono_set (iUnion_subset hQO)
  obtain ⟨n, hn⟩ : ∃ n, ∑' k, f (k + n) < η := by
    have h := ENNReal.tendsto_sum_nat_add f (ne_top_of_le_ne_top hgO.ne hfsum)
    exact ((h.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hη0))).exists)
  set R := O \ ⋃ i ∈ Finset.range n, Q i with hRdef
  have hRm : MeasurableSet R := hOo.measurableSet.diff
    (Finset.measurableSet_biUnion _ fun i _ => (hQo i).measurableSet)
  have hRQ : ∀ i ∈ Finset.range n, Disjoint R (Q i) := fun i hi =>
    Set.disjoint_left.2 fun y hy hyQ => hy.2 (mem_iUnion₂.2 ⟨i, hi, hyQ⟩)
  have hgR : ∫⁻ y in R, g y ≤ η := by
    have hsub' : R ⊆ (⋃ k, Q (k + n)) ∪ (O \ ⋃ i, Q i) := by
      intro y hy
      by_cases hyQ : y ∈ ⋃ i, Q i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hyQ
        have hin : n ≤ i := by
          by_contra h
          exact hy.2 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hi⟩)
        exact Or.inl (mem_iUnion.2 ⟨i - n, by rw [Nat.sub_add_cancel hin]; exact hi⟩)
      · exact Or.inr ⟨hy.1, hyQ⟩
    calc ∫⁻ y in R, g y ≤ (∫⁻ y in ⋃ k, Q (k + n), g y) + ∫⁻ y in O \ ⋃ i, Q i, g y :=
          (lintegral_mono_set hsub').trans (lintegral_union_le _ _ _)
      _ = ∑' k, f (k + n) := by
          rw [setLIntegral_measure_zero _ _ hnull, add_zero,
            lintegral_iUnion (fun k => (hQo _).measurableSet)
              (fun k l hkl => hdisj (by omega : k + n ≠ l + n))]
      _ ≤ η := hn.le
  -- the tolerance `τ = η/(n+1)`
  set τ : ℝ≥0∞ := η * ((n : ℝ≥0∞) + 1)⁻¹ with hτ
  have hτ0 : τ ≠ 0 := mul_ne_zero hη0 (ENNReal.inv_ne_zero.2 (by simp))
  have hnτ : (n : ℝ≥0∞) * τ ≤ η := by
    rw [hτ, mul_comm η, ← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  -- near-optimal correctors on each cube (4.27)
  have hmlocfin : ∀ ε i, mloc (W ε) (Oe ε) u (Q i) ≠ ⊤ := fun ε i =>
    ne_top_of_le_ne_top (ne_top_of_le_ne_top hgO.ne (lintegral_mono_set (hQO i)))
      (mloc_le_growth (hC4 ε) (Oe ε) u (Q i))
  have hexφ : ∀ ε i, ∃ φ ∈ (W1p0ae p (Q i) : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
      ∫⁻ y in Q i, (Oe ε).indicator (fun y => W ε y (u.grad y + φ.2 y)) y ≤
        mloc (W ε) (Oe ε) u (Q i) + τ := by
    intro ε i
    have h := ENNReal.lt_add_right (hmlocfin ε i) hτ0
    conv_lhs at h => rw [mloc]
    simp only [iInf_lt_iff] at h
    obtain ⟨φ, hφ, h⟩ := h
    exact ⟨φ, hφ, h.le⟩
  choose φ hφmem hφle using hexφ
  have hΦ : ∀ ε, finSum (φ ε) n ∈ W1p0ae p O := fun ε => finSum_mem hQO (hφmem ε) n
  set w : ∀ ε, W1p N m p (Oe ε) := fun ε =>
    (W1p.addW1p0 hOo hOb u (finSum (φ ε) n) (hΦ ε)).restrict (hsub ε) with hw
  refine ⟨w, ?_, ?_⟩
  · ------------------------------------------------------------------
    -- the `Lᵖ` estimate (4.31)
    intro ε hε hεδ
    set Mg := 2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ *
      ((∫⁻ y in O, g y) + 1) + ∫⁻ y in O, ‖u.grad y‖ₑ ^ p.toReal)
    have hfun : (w ε).toFun - u.toFun = (finSum (φ ε) n).1 := by
      funext y; simp [hw, W1p.restrict, W1p.addW1p0]
    rw [hfun, eLpNorm_rpow_eq_lintegral hp0 hp]
    have hdec := lintegral_le_sum_add_rest (fun y => ‖(finSum (φ ε) n).1 y‖ₑ ^ p.toReal)
      (Oe ε) Q n
    have hrest : ∫⁻ y in Oe ε \ ⋃ j ∈ Finset.range n, Q j,
        ‖(finSum (φ ε) n).1 y‖ₑ ^ p.toReal = 0 := by
      have hR' : MeasurableSet (Oe ε \ ⋃ j ∈ Finset.range n, Q j) := (hOeo ε).measurableSet.diff
        (Finset.measurableSet_biUnion _ fun i _ => (hQo i).measurableSet)
      have h0 := (finSum_ae_zero_off (r := fun i => (cf i).1) (c := fun i => (cf i).2)
        (hφmem ε) n hR' fun i hi => Set.disjoint_left.2 fun y hy hyQ =>
          hy.2 (mem_iUnion₂.2 ⟨i, hi, hyQ⟩)).1
      have hpos : (0 : ℝ) < p.toReal := by linarith
      calc _ = ∫⁻ _ in Oe ε \ ⋃ j ∈ Finset.range n, Q j, (0 : ℝ≥0∞) :=
            lintegral_congr_ae (h0.mono fun y hy => by
              simp only [hy, Pi.zero_apply, enorm_zero, ENNReal.zero_rpow_of_pos hpos])
        _ = 0 := lintegral_zero
    have hcube : ∀ j ∈ Finset.range n, ∫⁻ y in Oe ε ∩ Q j, ‖(finSum (φ ε) n).1 y‖ₑ ^ p.toReal ≤
        (C : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal ((1 + 2 * c) * δ) ^ p.toReal *
          (2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ *
            (∫⁻ y in Q j, (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y) +
            ∫⁻ y in Q j, ‖u.grad y‖ₑ ^ p.toReal)) := by
      intro j hj
      have heq := (finSum_ae_eq_on hQo hdisj (hφmem ε) (Finset.mem_range.1 hj)).1
      have heq' : (finSum (φ ε) n).1 =ᵐ[volume.restrict (Oe ε ∩ Q j)] (φ ε j).1 :=
        ae_mono (Measure.restrict_mono inter_subset_right le_rfl) heq
      rw [lintegral_congr_ae (heq'.mono fun y hy => by rw [hy])]
      refine (hP ε hε _ _ (hQO j) _ (hφmem ε j)).trans ?_
      have hreal : (cf j).1 + 2 * c * ε ≤ (1 + 2 * c) * δ := by
        have := (hr j).2
        nlinarith [mul_le_mul_of_nonneg_left hεδ hc]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal hreal) (by linarith)) (by positivity)) ?_ (by positivity)
        (by positivity)
      · -- the gradient estimate
        have hmeas : AEMeasurable (fun y => ‖u.grad y‖ₑ ^ p.toReal)
            (volume.restrict (Oe ε ∩ Q j)) :=
          ((u.memLp_grad.1.mono_measure (Measure.restrict_mono
            (inter_subset_left.trans (hsub ε)) le_rfl)).enorm.pow_const _)
        calc ∫⁻ y in Oe ε ∩ Q j, ‖(φ ε j).2 y‖ₑ ^ p.toReal
            ≤ ∫⁻ y in Oe ε ∩ Q j, 2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ *
                (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y +
                ‖u.grad y‖ₑ ^ p.toReal) := by
              refine setLIntegral_mono' ((hOeo ε).measurableSet.inter (hQo j).measurableSet)
                fun y hy => ?_
              rw [indicator_of_mem hy.1]
              exact enorm_grad_rpow_le hpr1 hα (hC3 ε) y _ _
          _ = 2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ * (∫⁻ y in Oe ε ∩ Q j,
                (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y) +
                ∫⁻ y in Oe ε ∩ Q j, ‖u.grad y‖ₑ ^ p.toReal) := by
              rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
                ENNReal.ofNat_ne_top), lintegral_add_right' _ hmeas,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
                (lintegral_mono_set inter_subset_right) (by positivity))
                (lintegral_mono_set inter_subset_right)) (by positivity)
    -- summing over the cubes
    have hsumW : ∑ j ∈ Finset.range n,
        ∫⁻ y in Q j, (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y ≤
        (∫⁻ y in O, g y) + 1 := by
      calc ∑ j ∈ Finset.range n,
            ∫⁻ y in Q j, (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y
          ≤ ∑ j ∈ Finset.range n, (mloc (W ε) (Oe ε) u (Q j) + τ) :=
            Finset.sum_le_sum fun j _ => hφle ε j
        _ = (∑ j ∈ Finset.range n, mloc (W ε) (Oe ε) u (Q j)) + n * τ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (∑ j ∈ Finset.range n, ∫⁻ y in Q j, g y) + 1 :=
            add_le_add (Finset.sum_le_sum fun j _ => mloc_le_growth (hC4 ε) (Oe ε) u (Q j))
              (hnτ.trans hη1)
        _ ≤ (∫⁻ y in O, g y) + 1 := by
            refine add_le_add ?_ le_rfl
            rw [← lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij)
              (fun i _ => (hQo i).measurableSet)]
            exact lintegral_mono_set (iUnion₂_subset fun i _ => hQO i)
    have hsumG : ∑ j ∈ Finset.range n, ∫⁻ y in Q j, ‖u.grad y‖ₑ ^ p.toReal ≤
        ∫⁻ y in O, ‖u.grad y‖ₑ ^ p.toReal := by
      rw [← lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij)
        (fun i _ => (hQo i).measurableSet)]
      exact lintegral_mono_set (iUnion₂_subset fun i _ => hQO i)
    calc ∫⁻ y in Oe ε, ‖(finSum (φ ε) n).1 y‖ₑ ^ p.toReal
        ≤ ∑ j ∈ Finset.range n, ∫⁻ y in Oe ε ∩ Q j, ‖(finSum (φ ε) n).1 y‖ₑ ^ p.toReal := by
          exact hdec.trans (by rw [hrest, add_zero])
      _ ≤ ∑ j ∈ Finset.range n, (C : ℝ≥0∞) ^ p.toReal *
            ENNReal.ofReal ((1 + 2 * c) * δ) ^ p.toReal *
          (2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ *
            (∫⁻ y in Q j, (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y) +
            ∫⁻ y in Q j, ‖u.grad y‖ₑ ^ p.toReal)) := Finset.sum_le_sum hcube
      _ = (C : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal ((1 + 2 * c) * δ) ^ p.toReal *
          (2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ * (∑ j ∈ Finset.range n,
            ∫⁻ y in Q j, (Oe ε).indicator (fun y => W ε y (u.grad y + (φ ε j).2 y)) y) +
            ∑ j ∈ Finset.range n, ∫⁻ y in Q j, ‖u.grad y‖ₑ ^ p.toReal)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hsumW (by positivity)) hsumG) (by positivity))
          (by positivity)
  · ------------------------------------------------------------------
    -- the energy estimate (4.26)–(4.27)
    have hI : ∀ ε, intEnergy W Oe ε (w ε) ≤
        (∑ j ∈ Finset.range n, mloc (W ε) (Oe ε) u (Q j)) + 2 * η := by
      intro ε
      set F : Sp N → ℝ≥0∞ := fun y =>
        (Oe ε).indicator (fun y => W ε y (u.grad y + (finSum (φ ε) n).2 y)) y with hF
      have hIF : intEnergy W Oe ε (w ε) = ∫⁻ y in O, F y := by
        rw [hF, lintegral_indicator (hOeo ε).measurableSet,
          Measure.restrict_restrict (hOeo ε).measurableSet, inter_eq_left.2 (hsub ε)]
        rfl
      rw [hIF]
      have hdec := lintegral_le_sum_add_rest F O Q n
      have hcube : ∀ j ∈ Finset.range n, ∫⁻ y in O ∩ Q j, F y ≤
          mloc (W ε) (Oe ε) u (Q j) + τ := by
        intro j hj
        rw [inter_eq_right.2 (hQO j)]
        have heq := (finSum_ae_eq_on hQo hdisj (hφmem ε) (Finset.mem_range.1 hj)).2
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hφle ε j)
        filter_upwards [heq] with y hy
        by_cases hyS : y ∈ Oe ε <;> simp [hF, hyS, hy]
      have hrest : ∫⁻ y in O \ ⋃ j ∈ Finset.range n, Q j, F y ≤ η := by
        have h0 := (finSum_ae_zero_off (r := fun i => (cf i).1) (c := fun i => (cf i).2)
          (hφmem ε) n hRm hRQ).2
        refine le_trans (lintegral_mono_ae ?_) hgR
        filter_upwards [h0] with y hy
        refine (indicator_le_self _ _ y).trans ?_
        show W ε y (u.grad y + (finSum (φ ε) n).2 y) ≤ g y
        rw [hy, Pi.zero_apply, add_zero]
        exact hC4 ε y _
      calc ∫⁻ y in O, F y
          ≤ (∑ j ∈ Finset.range n, ∫⁻ y in O ∩ Q j, F y) +
              ∫⁻ y in O \ ⋃ j ∈ Finset.range n, Q j, F y := hdec
        _ ≤ (∑ j ∈ Finset.range n, (mloc (W ε) (Oe ε) u (Q j) + τ)) + η :=
            add_le_add (Finset.sum_le_sum hcube) hrest
        _ = (∑ j ∈ Finset.range n, mloc (W ε) (Oe ε) u (Q j)) + (n * τ + η) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              add_assoc]
        _ ≤ (∑ j ∈ Finset.range n, mloc (W ε) (Oe ε) u (Q j)) + 2 * η := by
            gcongr; rw [two_mul]; exact add_le_add hnτ le_rfl
    calc limsup (fun ε => intEnergy W Oe ε (w ε)) (𝓝[>] 0)
        ≤ limsup (fun ε => (∑ j ∈ Finset.range n, mloc (W ε) (Oe ε) u (Q j)) + 2 * η)
            (𝓝[>] 0) :=
          limsup_le_limsup (Eventually.of_forall hI) (by isBoundedDefault) (by isBoundedDefault)
      _ ≤ limsup (fun ε => ∑ j ∈ Finset.range n, mloc (W ε) (Oe ε) u (Q j)) (𝓝[>] 0) +
            2 * η := by
          refine (ennreal_limsup_add_le _ _).trans (add_le_add le_rfl ?_)
          exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)
      _ ≤ (∑ j ∈ Finset.range n, mbar W Oe u (Q j)) + 2 * η :=
          add_le_add (ennreal_limsup_sum_le (fun j ε => mloc (W ε) (Oe ε) u (Q j)) n) le_rfl
      _ ≤ (∑' j, mbar W Oe u (Q j)) + 2 * η := add_le_add (ENNReal.sum_le_tsum _) le_rfl
      _ ≤ (vitaliDelta (mbar W Oe u) δ O + η) + 2 * η := add_le_add hcfle.le le_rfl
      _ ≤ V + 3 * η := by
          rw [add_assoc, show η + 2 * η = 3 * η by ring]
          exact add_le_add hVd le_rfl

/-- **Step 2 of the proof of Proposition 3.2**, eq. (4.25):
`Γ(Lᵖ(O_ε,O))-limsup_{ε→0} I_ε(u) ≤ m̄^{ω,*}_u(O)` (by diagonalization in `(δ, ε)`). -/
theorem gammaLimsup_le_vitaliEnv [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α β : ℝ} (hα : 0 < α)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (u : W1p N m p O) :
    GammaLimsupOe (intEnergy W Oe) u ≤ vitaliEnv (mbar W Oe u) O := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set V := vitaliEnv (mbar W Oe u) O
  by_cases hV : V = ⊤
  · rw [hV]; exact le_top
  obtain ⟨C, -, c, hc, hP⟩ := poincare_perforated' hp hOo hsub
    (fun ε => (hOeo ε).measurableSet) hC2
  set Mg : ℝ≥0∞ := 2 ^ (p.toReal - 1) * (ENNReal.ofReal α⁻¹ *
    ((∫⁻ y in O, ENNReal.ofReal β * (1 + ‖u.grad y‖ₑ ^ p.toReal)) + 1) +
    ∫⁻ y in O, ‖u.grad y‖ₑ ^ p.toReal) with hMg
  have hpr1 := one_le_toReal_of_fact hp
  have hMgt : Mg ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      ENNReal.ofNat_ne_top) (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨(lintegral_growth_lt_top hp hp0 hOb u β).ne,
        ENNReal.one_ne_top⟩), ?_⟩)
    rw [← eLpNorm_rpow_eq_lintegral hp0 hp]
    exact ENNReal.rpow_ne_top_of_nonneg hpr.le u.memLp_grad.2.ne
  set δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδk
  have hδk0 : ∀ k, 0 < δk k := fun k => by positivity
  set ηk : ℕ → ℝ≥0∞ := fun k => ((k : ℝ≥0∞) + 1)⁻¹ with hηk
  have hηk0 : ∀ k, ηk k ≠ 0 := fun k => ENNReal.inv_ne_zero.2 (by simp)
  have hηk1 : ∀ k, ηk k ≤ 1 := fun k => ENNReal.inv_le_one.2 le_add_self
  have hηkt : ∀ k, ηk k ≠ ⊤ := fun k => ENNReal.inv_ne_top.2 (by simp)
  choose w hwL hwI using fun k => step2_family hp hOo hOb hOeo hsub W hα hC3 hC4 hc hP u hV
    (hδk0 k) (hηk0 k) (hηk1 k)
  set D : ℕ → ℝ≥0∞ := fun k => ((C : ℝ≥0∞) ^ p.toReal *
    ENNReal.ofReal ((1 + 2 * c) * δk k) ^ p.toReal * Mg) ^ (1 / p.toReal) with hD
  -- `D_k → 0`
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 + 2 * c) * δk k) atTop (𝓝 ((1 + 2 * c) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h1
    have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + 2 * c) * δk k) ^ p.toReal) atTop
        (𝓝 (ENNReal.ofReal 0 ^ p.toReal)) :=
      ((ENNReal.continuous_rpow_const).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto 0).comp h1)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpr] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) ^ p.toReal) h2
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hpr.le ENNReal.coe_ne_top))
    rw [mul_zero] at h3
    have h4 := ENNReal.Tendsto.mul_const h3 (Or.inr hMgt)
    rw [zero_mul] at h4
    have h5 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto _).comp h4
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h5
  -- the diagonal
  set P : ℕ → ℝ → Prop := fun k ε =>
    eLpNorm ((w k ε).toFun - u.toFun) p (volume.restrict (Oe ε)) ≤ D k ∧
      intEnergy W Oe ε (w k ε) ≤ V + 4 * ηk k with hPdef
  have hPev : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P k ε := by
    intro k
    have hlt : V + 3 * ηk k < V + 4 * ηk k := by
      refine ENNReal.add_lt_add_left hV ?_
      exact ENNReal.mul_lt_mul_left (hηk0 k) (hηkt k) (by norm_num)
    have hI := eventually_lt_of_limsup_lt ((hwI k).trans_lt hlt)
    filter_upwards [Ioo_mem_nhdsGT (hδk0 k), hI] with ε hε hεI
    refine ⟨?_, hεI.le⟩
    have h := hwL k ε hε.1 hε.2.le
    calc eLpNorm ((w k ε).toFun - u.toFun) p (volume.restrict (Oe ε))
        = (eLpNorm ((w k ε).toFun - u.toFun) p (volume.restrict (Oe ε)) ^ p.toReal) ^
            (1 / p.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
      _ ≤ D k := ENNReal.rpow_le_rpow h (by positivity)
  obtain ⟨κ, hκ, hev⟩ := exists_diagonal_nhdsGT P hPev
  set v : ∀ ε, W1p N m p (Oe ε) := fun ε => w (κ ε) ε
  have hconv : LpConv p Oe (fun ε => (v ε).toFun) u.toFun := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hDlim.comp hκ)
      (Eventually.of_forall fun _ => bot_le) (hev.mono fun ε hε => hε.1)
  have hηlim : Tendsto (fun ε => V + 4 * ηk (κ ε)) (𝓝[>] 0) (𝓝 (V + 4 * 0)) := by
    have h : Tendsto ηk atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp [hηk]
    exact tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (h.comp hκ) (Or.inr (by norm_num)))
  rw [mul_zero, add_zero] at hηlim
  calc GammaLimsupOe (intEnergy W Oe) u
      ≤ limsup (fun ε => intEnergy W Oe ε (v ε)) (𝓝[>] 0) := iInf₂_le v hconv
    _ ≤ limsup (fun ε => V + 4 * ηk (κ ε)) (𝓝[>] 0) :=
        limsup_le_limsup (hev.mono fun ε hε => hε.2) (by isBoundedDefault) (by isBoundedDefault)
    _ = V := hηlim.limsup_eq

/-- **Proposition 3.2** (`MainResult-Prop2`), for a fixed realization `ω` at which (C₂)–(C₄) hold:
`(Γ(Lᵖ(O_ε,O))-limsup_{ε→0} I_ε)(u) ≤ ∫_O limsup_{ρ→0} limsup_{ε→0} 𝓗^ρ[W_ε;O_ε](x,∇u(x)) dx`
for all `u ∈ W^{1,p}(O;ℝᵐ)`. -/
theorem gammaLimsup_le [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (u : W1p N m p O) :
    GammaLimsupOe (intEnergy W Oe) u ≤ ∫⁻ x in O, HupperLim p W Oe x (u.grad x) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- Step 2
  refine (gammaLimsup_le_vitaliEnv hp hOo hOb hOeo hsub hC2 W hα hC3 hC4 u).trans ?_
  -- Step 3: the Vitali envelope and the density of `m̄^ω_u`
  set Gβ : Mat m N → ℝ≥0∞ := fun ξ => ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal) with hGβ
  have hGβm : Measurable Gβ :=
    measurable_const.mul (measurable_const.add (measurable_enorm.pow_const _))
  set g : Sp N → ℝ≥0∞ := fun y => Gβ (u.measurableGrad y)
  have hgm : Measurable g := hGβm.comp u.measurableGrad_measurable
  have hgO : ∫⁻ y in O, g y < ⊤ := by
    rw [← W1p.lintegral_G_grad_eq_measurableGrad u Gβ hOo]
    exact lintegral_growth_lt_top hp hp0 hOb u β
  have hdom : ∀ A, IsOpen A → A ⊆ O → mbar W Oe u A ≤ ∫⁻ x in A, g x := by
    intro A hA hAO
    rw [← W1p.lintegral_G_grad_eq_measurableGrad_on u Gβ hOo.measurableSet hA.measurableSet hAO]
    exact mbar_le_growth hC4 Oe u A
  have hsubadd : ∀ A U V, IsOpen A → IsOpen U → IsOpen V → A ⊆ O → Disjoint U V → U ∪ V ⊆ A →
      volume (A \ (U ∪ V)) = 0 → mbar W Oe u A ≤ mbar W Oe u U + mbar W Oe u V :=
    fun A U V _ hU hV _ hUV hUVA hnull => mbar_subadd W Oe u hU hV hUV hUVA hnull
  obtain ⟨dS, hdS, henv⟩ := vitaliEnvelopeUpper O hOo hOb (mbar W Oe u) g hgm hgO hdom hsubadd
  refine (henv O hOo le_rfl).trans ?_
  -- Step 4 at a.e. point, and Step 5
  refine lintegral_mono_ae ?_
  have hLeb := W1p.ae_tendsto_lintegral_G_grad_cube_ratio u (fun ξ => ‖ξ‖ₑ ^ p.toReal) hOo
    (measurable_enorm.pow_const _) (by
      rw [← eLpNorm_rpow_eq_lintegral hp0 hp]
      exact ENNReal.rpow_lt_top_of_nonneg hpr.le u.memLp_grad.2.ne)
  have hZ' := (ae_restrict_iff' hOo.measurableSet).2 (hZ u)
  filter_upwards [hdS, hLeb, hZ', ae_restrict_mem hOo.measurableSet] with x hxS hxL hxZ hxO
  obtain ⟨a, ha⟩ := hxZ
  -- the Lebesgue point of `|∇u|ᵖ`, with the weak gradient
  have hxL' : Tendsto (fun ρ => (∫⁻ y in cube ρ x, ‖u.grad y‖ₑ ^ p.toReal) / volume (cube ρ x))
      (𝓝[>] 0) (𝓝 (‖u.grad x‖ₑ ^ p.toReal)) := by
    refine hxL.2.congr' ?_
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hOo x hxO
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * δ₀ by linarith)] with ρ hρ
    have hcube : cube ρ x ⊆ O := fun y hy => hball (by
      rw [cube_eq_ball hρ.1] at hy; exact ball_subset_ball (by linarith [hρ.2]) hy)
    rw [W1p.lintegral_G_grad_eq_measurableGrad_on u (fun ξ => ‖ξ‖ₑ ^ p.toReal)
      hOo.measurableSet (isOpen_cube _ _).measurableSet hcube]
  rw [← hxS.limsup_eq]
  exact limsup_mbar_ratio_le hp hOo hOb Oe W hβ hC4 u hxO ha hxL'

end StochHomog
