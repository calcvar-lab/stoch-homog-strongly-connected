import Mathlib

/-!
# Birkhoff's pointwise ergodic theorem (bounded functions)

Mathlib has Birkhoff sums and averages but no pointwise ergodic theorem. We prove it for bounded
measurable functions, which is what the subadditive ergodic theorem needs (the processes satisfy
`0 ≤ 𝒮(A) ≤ C|A|`):

* `setIntegral_maxBirkhoff_nonneg`: Garsia's maximal ergodic lemma;
* `ae_tendsto_birkhoffAverage`: the averages `Aₙf = n⁻¹ ∑_{i<n} f ∘ Tⁱ` converge a.e.;
* `BirkhoffLimit`: the limit `f*` is bounded, measurable, `T`-invariant a.e., and
  `∫_A f* = ∫_A f` for every set `A` with `T⁻¹A = A` a.e.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace StochHomog

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Ω}

theorem integral_comp_of_measurePreserving (hT : MeasurePreserving T P P) {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) : ∫ ω, g (T ω) ∂P = ∫ ω, g ω ∂P := by
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hg)]

theorem measurable_birkhoffSum (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffSum T f n) := by
  have : birkhoffSum T f n = fun ω => ∑ k ∈ Finset.range n, f (T^[k] ω) := rfl
  rw [this]
  exact Finset.measurable_sum _ fun k _ => hf.comp (hT.iterate k)

theorem abs_birkhoffSum_le {f : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (n : ℕ) (ω : Ω) :
    |birkhoffSum T f n ω| ≤ n * B := by
  have : birkhoffSum T f n ω = ∑ k ∈ Finset.range n, f (T^[k] ω) := rfl
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range n, |f (T^[k] ω)| ≤ ∑ _k ∈ Finset.range n, B :=
        Finset.sum_le_sum fun k _ => hB _
    _ = n * B := by simp

/-- `M_n = max_{0 ≤ k ≤ n} S_k f`. -/
noncomputable def maxBirkhoff (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun k => birkhoffSum T f k ω

theorem maxBirkhoff_nonneg (f : Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ maxBirkhoff T f n ω := by
  have : birkhoffSum T f 0 ω ≤ maxBirkhoff T f n ω :=
    Finset.le_sup' (fun k => birkhoffSum T f k ω) (by simp)
  simpa using this

theorem birkhoffSum_le_maxBirkhoff (f : Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    birkhoffSum T f k ω ≤ maxBirkhoff T f n ω :=
  Finset.le_sup' (fun k => birkhoffSum T f k ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

theorem maxBirkhoff_mono (f : Ω → ℝ) {n n' : ℕ} (h : n ≤ n') (ω : Ω) :
    maxBirkhoff T f n ω ≤ maxBirkhoff T f n' ω :=
  Finset.sup'_le _ _ fun k hk => birkhoffSum_le_maxBirkhoff f
    ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans h) ω

theorem maxBirkhoff_le (f : Ω → ℝ) {n : ℕ} {ω : Ω} (hpos : 0 < maxBirkhoff T f n ω) :
    maxBirkhoff T f n ω ≤ f ω + maxBirkhoff T f n (T ω) := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' ((⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty))
    (fun k => birkhoffSum T f k ω)
  rw [show maxBirkhoff T f n ω = birkhoffSum T f k ω from hkeq] at hpos ⊢
  cases k with
  | zero => simp at hpos
  | succ j =>
    rw [birkhoffSum_succ']
    have hj : j ≤ n := Nat.le_of_lt_succ (Nat.lt_of_succ_lt (Finset.mem_range.1 hk))
    linarith [birkhoffSum_le_maxBirkhoff (T := T) f hj (T ω)]

theorem measurable_maxBirkhoff (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (maxBirkhoff T f n) := by
  have := Finset.measurable_sup' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
    (f := fun k => birkhoffSum T f k) fun k _ => measurable_birkhoffSum hT hf k
  convert this using 1
  funext ω
  exact (Finset.sup'_apply _ _ ω).symm

theorem maxBirkhoff_le_bound {f : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (n : ℕ) (ω : Ω) :
    maxBirkhoff T f n ω ≤ n * B := by
  refine Finset.sup'_le _ _ fun k hk => ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact (le_abs_self _).trans ((abs_birkhoffSum_le hB k ω).trans
    (mul_le_mul_of_nonneg_right hkn hB0))

/-- **Garsia's maximal ergodic lemma**: `∫_{M_n > 0} f ≥ 0`. -/
theorem setIntegral_maxBirkhoff_nonneg [IsFiniteMeasure P] (hT : MeasurePreserving T P P)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (n : ℕ) :
    0 ≤ ∫ ω in {ω | 0 < maxBirkhoff T f n ω}, f ω ∂P := by
  set M := maxBirkhoff T f n
  have hMm : Measurable M := measurable_maxBirkhoff hT.measurable hf n
  have hM0 : ∀ ω, 0 ≤ M ω := maxBirkhoff_nonneg f n
  have hMi : Integrable M P := by
    refine Integrable.of_bound hMm.aestronglyMeasurable (n * B) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hM0 ω)]; exact maxBirkhoff_le_bound hB n ω
  have hMTi : Integrable (fun ω => M (T ω)) P :=
    (hT.integrable_comp hMm.aestronglyMeasurable).2 hMi
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  set E := {ω | 0 < M ω}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hMm
  have h1 : ∫ ω in E, (M ω - M (T ω)) ∂P ≤ ∫ ω in E, f ω ∂P := by
    refine setIntegral_mono_on (hMi.sub hMTi).integrableOn hfi.integrableOn hEm fun ω hω => ?_
    have := maxBirkhoff_le (T := T) f (n := n) hω
    linarith
  have h2 : ∫ ω in E, M ω ∂P = ∫ ω, M ω ∂P := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => ?_
    exact le_antisymm (not_lt.1 hω) (hM0 ω)
  have h3 : ∫ ω in E, M (T ω) ∂P ≤ ∫ ω, M (T ω) ∂P :=
    setIntegral_le_integral hMTi (Eventually.of_forall fun ω => hM0 _)
  have h4 : ∫ ω, M (T ω) ∂P = ∫ ω, M ω ∂P :=
    integral_comp_of_measurePreserving hT hMm.aestronglyMeasurable
  rw [integral_sub hMi.integrableOn hMTi.integrableOn, h2] at h1
  linarith

/-! ### Invariant sets -/

theorem iterate_mem_iff {E : Set Ω} (hE : T ⁻¹' E = E) (i : ℕ) (ω : Ω) :
    T^[i] ω ∈ E ↔ ω ∈ E := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', ← ih]
    exact (Set.ext_iff.1 hE (T^[i] ω))

/-- Garsia's lemma on an invariant set: if every point of the invariant set `E` has a positive
Birkhoff sum, then `∫_E f ≥ 0`. -/
theorem setIntegral_nonneg_of_invariant [IsFiniteMeasure P] (hT : MeasurePreserving T P P)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) {E : Set Ω}
    (hEm : MeasurableSet E) (hE : T ⁻¹' E = E)
    (hpos : ∀ ω ∈ E, ∃ k, 0 < birkhoffSum T f k ω) : 0 ≤ ∫ ω in E, f ω ∂P := by
  set g := E.indicator f
  have hgm : Measurable g := hf.indicator hEm
  have hgB : ∀ ω, |g ω| ≤ B := fun ω => by
    by_cases hω : ω ∈ E
    · simp only [g, indicator_of_mem hω]; exact hB ω
    · simp only [g, indicator_of_notMem hω, abs_zero]; exact (abs_nonneg _).trans (hB ω)
  have hSin : ∀ ω ∈ E, ∀ k, birkhoffSum T g k ω = birkhoffSum T f k ω := fun ω hω k =>
    Finset.sum_congr rfl fun i _ => indicator_of_mem ((iterate_mem_iff hE i ω).2 hω) f
  have hSout : ∀ ω ∉ E, ∀ k, birkhoffSum T g k ω = 0 := fun ω hω k =>
    Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hω ((iterate_mem_iff hE i ω).1 h)) f
  set F : ℕ → Set Ω := fun n => {ω | 0 < maxBirkhoff T g n ω}
  have hFE : ∀ n, F n ⊆ E := fun n ω hω => by
    by_contra hωE
    have : maxBirkhoff T g n ω ≤ 0 := Finset.sup'_le _ _ fun k _ => (hSout ω hωE k).le
    exact absurd hω (not_lt.2 this)
  have hFm : ∀ n, MeasurableSet (F n) := fun n =>
    measurableSet_lt measurable_const (measurable_maxBirkhoff hT.measurable hgm n)
  have hmono : Monotone F := fun n n' h ω hω =>
    lt_of_lt_of_le hω (maxBirkhoff_mono g h ω)
  have hU : (⋃ n, F n) = E := by
    refine Subset.antisymm (iUnion_subset hFE) fun ω hω => ?_
    obtain ⟨k, hk⟩ := hpos ω hω
    refine mem_iUnion.2 ⟨k, lt_of_lt_of_le ?_ (birkhoffSum_le_maxBirkhoff g le_rfl ω)⟩
    rwa [hSin ω hω k]
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  have hnn : ∀ n, 0 ≤ ∫ ω in F n, f ω ∂P := fun n => by
    have h := setIntegral_maxBirkhoff_nonneg hT hgm hgB n
    rwa [setIntegral_congr_fun (hFm n) fun ω hω => indicator_of_mem (hFE n hω) f] at h
  have hlim := tendsto_setIntegral_of_monotone hFm hmono hfi.integrableOn
  rw [hU] at hlim
  exact ge_of_tendsto' hlim hnn

/-! ### Convergence -/

theorem birkhoffSum_sub_const (f : Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    birkhoffSum T (fun ω => f ω - c) n ω = birkhoffSum T f n ω - n * c := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

theorem birkhoffSum_const_sub (f : Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :
    birkhoffSum T (fun ω => c - f ω) n ω = n * c - birkhoffSum T f n ω := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

theorem birkhoffSum_eq_mul_average (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    birkhoffSum T f n ω = n * birkhoffAverage ℝ T f n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [birkhoffAverage, smul_eq_mul]
    field_simp

theorem abs_birkhoffAverage_le {f : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (n : ℕ) (ω : Ω) :
    |birkhoffAverage ℝ T f n ω| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hB0
  · simp only [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ hn']
    exact abs_birkhoffSum_le hB n ω

theorem measurable_birkhoffAverage (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) := by
  have : birkhoffAverage ℝ T f n = fun ω => (n : ℝ)⁻¹ * birkhoffSum T f n ω := rfl
  rw [this]
  exact (measurable_birkhoffSum hT hf n).const_mul _

/-- `Aₙf(Tω) - Aₙ₊₁f(ω) → 0`. -/
theorem tendsto_birkhoffAverage_comp_sub {f : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (ω : Ω) :
    Tendsto (fun n => birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f (n + 1) ω) atTop
      (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
  have hbd : ∀ n : ℕ, 1 ≤ n → |birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f (n + 1) ω|
      ≤ 2 * B / (n + 1) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hS := birkhoffSum_succ' T f n ω
    have e1 : birkhoffAverage ℝ T f n (T ω) = birkhoffSum T f n (T ω) / n := by
      simp [birkhoffAverage, div_eq_inv_mul]
    have e2 : birkhoffAverage ℝ T f (n + 1) ω = (f ω + birkhoffSum T f n (T ω)) / (n + 1) := by
      simp [birkhoffAverage, hS, div_eq_inv_mul]
    rw [e1, e2]
    have hSb := abs_birkhoffSum_le (T := T) hB n (T ω)
    have key : birkhoffSum T f n (T ω) / n - (f ω + birkhoffSum T f n (T ω)) / (n + 1) =
        (birkhoffSum T f n (T ω) / n - f ω) / (n + 1) := by
      field_simp; ring
    rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    gcongr
    calc |birkhoffSum T f n (T ω) / n - f ω| ≤ |birkhoffSum T f n (T ω) / n| + |f ω| :=
          abs_sub _ _
      _ ≤ B + B := by
          gcongr
          · rw [abs_div, Nat.abs_cast, div_le_iff₀ hn']; linarith
          · exact hB ω
      _ = 2 * B := by ring
  have h0 : Tendsto (fun n : ℕ => 2 * B / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * B)
    simpa [div_eq_mul_inv] using this
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]; exact hbd n hn

theorem measurableSet_frequently {p : ℕ → Ω → Prop} (hp : ∀ n, MeasurableSet {ω | p n ω}) :
    MeasurableSet {ω | ∃ᶠ n in atTop, p n ω} := by
  have : {ω | ∃ᶠ n in atTop, p n ω} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {ω | p n ω} := by
    ext ω; simp [frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    hp n

theorem frequently_lt_shift {u v : ℕ → ℝ} (h : Tendsto (fun n => u n - v (n + 1)) atTop (𝓝 0))
    {c d : ℝ} (hcd : c < d) (hu : ∃ᶠ n in atTop, u n < c) : ∃ᶠ n in atTop, v n < d := by
  have hev : ∀ᶠ n in atTop, u n - v (n + 1) > c - d := h.eventually (lt_mem_nhds (by linarith))
  have : ∃ᶠ n in atTop, v (n + 1) < d := (hu.and_eventually hev).mono fun n ⟨h1, h2⟩ => by linarith
  exact (tendsto_add_atTop_nat 1).frequently this

theorem frequently_lt_shift' {u v : ℕ → ℝ} (h : Tendsto (fun n => u n - v (n + 1)) atTop (𝓝 0))
    {c d : ℝ} (hcd : c < d) (hv : ∃ᶠ n in atTop, v n < c) : ∃ᶠ n in atTop, u n < d := by
  have hv' : ∃ᶠ n in atTop, v (n + 1) < c := by
    rw [frequently_atTop] at hv ⊢
    intro N
    obtain ⟨n, hn, hvn⟩ := hv (N + 1)
    exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hev : ∀ᶠ n in atTop, u n - v (n + 1) < d - c := h.eventually (gt_mem_nhds (by linarith))
  exact (hv'.and_eventually hev).mono fun n ⟨h1, h2⟩ => by linarith

/-- The set where the averages oscillate across `a < b`. -/
def birkhoffBad (T : Ω → Ω) (f : Ω → ℝ) (a b : ℝ) : Set Ω :=
  {ω | ∃ c : ℚ, (c : ℝ) < a ∧ ∃ᶠ n in atTop, birkhoffAverage ℝ T f n ω < c} ∩
    {ω | ∃ c : ℚ, b < (c : ℝ) ∧ ∃ᶠ n in atTop, (c : ℝ) < birkhoffAverage ℝ T f n ω}

theorem preimage_birkhoffBad {f : Ω → ℝ} {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) (a b : ℝ) :
    T ⁻¹' birkhoffBad T f a b = birkhoffBad T f a b := by
  ext ω
  have h := tendsto_birkhoffAverage_comp_sub (T := T) hB ω
  have hneg : Tendsto (fun n => -birkhoffAverage ℝ T f n (T ω) -
      -birkhoffAverage ℝ T f (n + 1) ω) atTop (𝓝 0) := by
    have := h.neg
    rw [neg_zero] at this
    exact this.congr fun n => by ring
  simp only [birkhoffBad, mem_preimage, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨⟨c, hc, hfr⟩, ⟨d, hd, hfr'⟩⟩
    obtain ⟨c', hcc', hc'a⟩ := exists_rat_btwn hc
    obtain ⟨d', hbd', hd'd⟩ := exists_rat_btwn hd
    refine ⟨⟨c', hc'a, frequently_lt_shift (u := fun n => birkhoffAverage ℝ T f n (T ω)) (v := fun n => birkhoffAverage ℝ T f n ω) h hcc' hfr⟩, ⟨d', hbd', ?_⟩⟩
    have := frequently_lt_shift (u := fun n => -birkhoffAverage ℝ T f n (T ω)) (v := fun n => -birkhoffAverage ℝ T f n ω) hneg (neg_lt_neg hd'd)
      (hfr'.mono fun n hn => neg_lt_neg hn)
    exact this.mono fun n hn => neg_lt_neg_iff.1 hn
  · rintro ⟨⟨c, hc, hfr⟩, ⟨d, hd, hfr'⟩⟩
    obtain ⟨c', hcc', hc'a⟩ := exists_rat_btwn hc
    obtain ⟨d', hbd', hd'd⟩ := exists_rat_btwn hd
    refine ⟨⟨c', hc'a, frequently_lt_shift' (u := fun n => birkhoffAverage ℝ T f n (T ω)) (v := fun n => birkhoffAverage ℝ T f n ω) h hcc' hfr⟩, ⟨d', hbd', ?_⟩⟩
    have := frequently_lt_shift' (u := fun n => -birkhoffAverage ℝ T f n (T ω)) (v := fun n => -birkhoffAverage ℝ T f n ω) hneg (neg_lt_neg hd'd)
      (hfr'.mono fun n hn => neg_lt_neg hn)
    exact this.mono fun n hn => neg_lt_neg_iff.1 hn

theorem measurableSet_birkhoffBad (hT : Measurable T) {f : Ω → ℝ} (hf : Measurable f)
    (a b : ℝ) : MeasurableSet (birkhoffBad T f a b) := by
  have hA := measurable_birkhoffAverage hT hf
  refine MeasurableSet.inter ?_ ?_
  · have : {ω | ∃ c : ℚ, (c : ℝ) < a ∧ ∃ᶠ n in atTop, birkhoffAverage ℝ T f n ω < c} =
        ⋃ c : ℚ, ⋃ (_ : (c : ℝ) < a), {ω | ∃ᶠ n in atTop, birkhoffAverage ℝ T f n ω < c} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ =>
      measurableSet_frequently fun n => measurableSet_lt (hA n) measurable_const
  · have : {ω | ∃ c : ℚ, b < (c : ℝ) ∧ ∃ᶠ n in atTop, (c : ℝ) < birkhoffAverage ℝ T f n ω} =
        ⋃ c : ℚ, ⋃ (_ : b < (c : ℝ)), {ω | ∃ᶠ n in atTop, (c : ℝ) < birkhoffAverage ℝ T f n ω} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ =>
      measurableSet_frequently fun n => measurableSet_lt measurable_const (hA n)

theorem measure_birkhoffBad [IsFiniteMeasure P] (hT : MeasurePreserving T P P) {f : Ω → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) {a b : ℝ} (hab : a < b) :
    P (birkhoffBad T f a b) = 0 := by
  set E := birkhoffBad T f a b
  have hEm := measurableSet_birkhoffBad hT.measurable hf a b
  have hE := preimage_birkhoffBad (T := T) hB a b
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  -- `∫_E (f - b) ≥ 0`
  have h1 : 0 ≤ ∫ ω in E, (f ω - b) ∂P := by
    refine setIntegral_nonneg_of_invariant hT (hf.sub_const b) (B := B + |b|) (fun ω => ?_)
      hEm hE fun ω hω => ?_
    · exact (abs_sub _ _).trans (by linarith [hB ω])
    · obtain ⟨c, hc, hfr⟩ := hω.2
      obtain ⟨n, hn, hcn⟩ := frequently_atTop.1 hfr 1
      refine ⟨n, ?_⟩
      rw [birkhoffSum_sub_const, birkhoffSum_eq_mul_average]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
  have h2 : 0 ≤ ∫ ω in E, (a - f ω) ∂P := by
    refine setIntegral_nonneg_of_invariant hT (f := fun ω => a - f ω)
      (measurable_const.sub hf) (B := B + |a|)
      (fun ω => ?_) hEm hE fun ω hω => ?_
    · exact (abs_sub _ _).trans (by linarith [hB ω, abs_nonneg a])
    · obtain ⟨c, hc, hfr⟩ := hω.1
      obtain ⟨n, hn, hcn⟩ := frequently_atTop.1 hfr 1
      refine ⟨n, ?_⟩
      rw [birkhoffSum_const_sub, birkhoffSum_eq_mul_average]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
  rw [integral_sub hfi.integrableOn (integrable_const _), setIntegral_const] at h1
  rw [integral_sub (integrable_const _) hfi.integrableOn, setIntegral_const] at h2
  simp only [smul_eq_mul] at h1 h2
  have hreal : P.real E ≤ 0 := by nlinarith
  have := le_antisymm hreal measureReal_nonneg
  rwa [measureReal_eq_zero_iff] at this

/-- **Birkhoff's pointwise ergodic theorem** (bounded functions): the averages converge a.e. -/
theorem ae_exists_tendsto_birkhoffAverage [IsFiniteMeasure P] (hT : MeasurePreserving T P P)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => birkhoffAverage ℝ T f n ω) atTop (𝓝 c) := by
  have hnull : P (⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b), birkhoffBad T f a b) = 0 :=
    measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab =>
      measure_birkhoffBad hT hf hB (by exact_mod_cast hab)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  set u := fun n => birkhoffAverage ℝ T f n ω
  have hb : ∀ n, |u n| ≤ B := fun n => abs_birkhoffAverage_le hB n ω
  have hbu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of ⟨B, fun n => (le_abs_self _).trans (hb n)⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of ⟨-B, fun n => by have := neg_abs_le (u n); linarith [hb n]⟩
  have hle : liminf u atTop ≤ limsup u atTop := liminf_le_limsup hbu hbl
  have hge : limsup u atTop ≤ liminf u atTop := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn ha1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn hb2
    refine hω (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨by exact_mod_cast hb1, ?_⟩⟩⟩)
    refine ⟨⟨c, hc2, frequently_lt_of_liminf_lt hbu.isCoboundedUnder_flip ?_⟩, ⟨d, hd1, frequently_lt_of_lt_limsup hbl.isCoboundedUnder_le ?_⟩⟩
    · exact hc1
    · exact hd2
  exact ⟨_, tendsto_of_liminf_eq_limsup rfl (le_antisymm hge hle) hbu hbl⟩

/-! ### The limit -/

theorem preimage_iterate_ae_eq (hT : MeasurePreserving T P P) {A : Set Ω}
    (hA : T ⁻¹' A =ᵐ[P] A) (i : ℕ) : T^[i] ⁻¹' A =ᵐ[P] A := by
  induction i with
  | zero => exact EventuallyEq.rfl
  | succ i ih =>
    rw [iterate_succ', preimage_comp]
    exact ((hT.iterate i).quasiMeasurePreserving.preimage_ae_eq hA).trans ih

theorem setIntegral_comp_iterate (hT : MeasurePreserving T P P) {f : Ω → ℝ}
    (hf : Measurable f) {A : Set Ω} (hAm : MeasurableSet A) (hA : T ⁻¹' A =ᵐ[P] A) (i : ℕ) :
    ∫ ω in A, f (T^[i] ω) ∂P = ∫ ω in A, f ω ∂P := by
  rw [← integral_indicator hAm, ← integral_indicator hAm]
  have h1 : A.indicator (fun ω => f (T^[i] ω)) =ᵐ[P] fun ω => A.indicator f (T^[i] ω) := by
    have e : (fun ω => A.indicator f (T^[i] ω)) = (T^[i] ⁻¹' A).indicator (fun ω => f (T^[i] ω)) :=
      by
        funext ω
        by_cases h : T^[i] ω ∈ A
        · simp [indicator_of_mem h, indicator_of_mem (show ω ∈ T^[i] ⁻¹' A from h)]
        · simp [indicator_of_notMem h, indicator_of_notMem (show ω ∉ T^[i] ⁻¹' A from h)]
    rw [e]
    exact indicator_ae_eq_of_ae_eq_set (preimage_iterate_ae_eq hT hA i).symm
  rw [integral_congr_ae h1]
  exact integral_comp_of_measurePreserving (hT.iterate i)
    (hf.indicator hAm).aestronglyMeasurable

/-- **Birkhoff's pointwise ergodic theorem** (bounded functions), with the properties of the
limit: bounded, measurable, `T`-invariant a.e., same integrals as `f` on invariant sets. -/
theorem exists_birkhoffLimit [IsFiniteMeasure P] (hT : MeasurePreserving T P P) {f : Ω → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    ∃ F : Ω → ℝ, Measurable F ∧ (∀ ω, |F ω| ≤ B) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => birkhoffAverage ℝ T f n ω) atTop (𝓝 (F ω))) ∧
      (∀ᵐ ω ∂P, F (T ω) = F ω) ∧
      ∀ A, MeasurableSet A → T ⁻¹' A =ᵐ[P] A → ∫ ω in A, F ω ∂P = ∫ ω in A, f ω ∂P := by
  have hA := measurable_birkhoffAverage hT.measurable hf
  set L : Ω → ℝ := fun ω => limUnder atTop fun n => birkhoffAverage ℝ T f n ω
  have hLm : Measurable L :=
    (StronglyMeasurable.limUnder fun n => (hA n).stronglyMeasurable).measurable
  set F : Ω → ℝ := fun ω => max (-B) (min B (L ω))
  have hFm : Measurable F := measurable_const.max (measurable_const.min hLm)
  have hFB : ∀ ω, |F ω| ≤ B := fun ω => by
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => birkhoffAverage ℝ T f n ω) atTop (𝓝 (F ω)) := by
    filter_upwards [ae_exists_tendsto_birkhoffAverage hT hf hB] with ω ⟨c, hc⟩
    have hL : L ω = c := hc.limUnder_eq
    have hcB : |c| ≤ B := le_of_tendsto' (continuous_abs.tendsto c |>.comp hc)
      fun n => abs_birkhoffAverage_le hB n ω
    have : F ω = c := by
      simp only [F, hL]
      rw [min_eq_right (le_abs_self c |>.trans hcB),
        max_eq_right (by linarith [neg_abs_le c])]
    rwa [this]
  refine ⟨F, hFm, hFB, hconv, ?_, fun A hAm hAinv => ?_⟩
  · filter_upwards [hconv, hT.quasiMeasurePreserving.ae hconv] with ω h1 h2
    have h3 := (h1.comp (tendsto_add_atTop_nat 1)).add (tendsto_birkhoffAverage_comp_sub (T := T) hB ω)
    rw [add_zero] at h3
    exact tendsto_nhds_unique (h3.congr fun n => by simp) h2 |>.symm
  · have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
    have hint : ∀ n, 1 ≤ n → ∫ ω in A, birkhoffAverage ℝ T f n ω ∂P = ∫ ω in A, f ω ∂P := by
      intro n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have e : (fun ω => birkhoffAverage ℝ T f n ω) =
          fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (T^[i] ω) := rfl
      rw [e, integral_const_mul, integral_finsetSum]
      · simp only [setIntegral_comp_iterate hT hf hAm hAinv, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        field_simp
      · intro i _
        exact ((hT.iterate i).integrable_comp hf.aestronglyMeasurable).2 hfi |>.integrableOn
    have hlim : Tendsto (fun n => ∫ ω in A, birkhoffAverage ℝ T f n ω ∂P) atTop
        (𝓝 (∫ ω in A, F ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun n => (hA n).aestronglyMeasurable) (integrable_const B)
        (fun n => Eventually.of_forall fun ω => ?_) (ae_restrict_of_ae hconv)
      rw [Real.norm_eq_abs]; exact abs_birkhoffAverage_le hB n ω
    refine tendsto_nhds_unique hlim ?_
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => (hint n hn).symm⟩)

/-! ### Two-sided averages over intervals for a `ℤ`-action -/

theorem sum_Ico_consecutive_int (f : ℤ → ℝ) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ∑ i ∈ Finset.Ico a b, f i + ∑ i ∈ Finset.Ico b c, f i = ∑ i ∈ Finset.Ico a c, f i := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico h1 h2]

theorem Ico_self_add_one_int (n : ℤ) : Finset.Ico n (n + 1) = {n} := by
  ext x; simp; omega

/-- Equality of two invariant functions with the same integrals on invariant sets. -/
theorem ae_eq_of_invariant [IsFiniteMeasure P] (hT : MeasurePreserving T P P) {G₁ G₂ : Ω → ℝ}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) {B : ℝ} (hB₁ : ∀ ω, |G₁ ω| ≤ B)
    (hB₂ : ∀ ω, |G₂ ω| ≤ B) (hi₁ : ∀ᵐ ω ∂P, G₁ (T ω) = G₁ ω) (hi₂ : ∀ᵐ ω ∂P, G₂ (T ω) = G₂ ω)
    (hint : ∀ A, MeasurableSet A → T ⁻¹' A =ᵐ[P] A → ∫ ω in A, G₁ ω ∂P = ∫ ω in A, G₂ ω ∂P) :
    G₁ =ᵐ[P] G₂ := by
  have hi : ∀ i : Ω → ℝ, Integrable i P → True := fun _ _ => trivial
  have int₁ : Integrable G₁ P := Integrable.of_bound h₁.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB₁ ω)
  have int₂ : Integrable G₂ P := Integrable.of_bound h₂.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB₂ ω)
  have key : ∀ {H₁ H₂ : Ω → ℝ}, Measurable H₁ → Measurable H₂ → Integrable H₁ P →
      Integrable H₂ P → (∀ᵐ ω ∂P, H₁ (T ω) = H₁ ω) → (∀ᵐ ω ∂P, H₂ (T ω) = H₂ ω) →
      (∀ A, MeasurableSet A → T ⁻¹' A =ᵐ[P] A → ∫ ω in A, H₁ ω ∂P = ∫ ω in A, H₂ ω ∂P) →
      ∀ᵐ ω ∂P, H₁ ω ≤ H₂ ω := by
    intro H₁ H₂ m₁ m₂ i₁ i₂ j₁ j₂ hint'
    set A := {ω | H₂ ω < H₁ ω}
    have hAm : MeasurableSet A := measurableSet_lt m₂ m₁
    have hAinv : T ⁻¹' A =ᵐ[P] A := by
      filter_upwards [j₁, j₂] with ω h1 h2
      show (H₂ (T ω) < H₁ (T ω)) = (H₂ ω < H₁ ω)
      rw [h1, h2]
    have h0 : ∫ ω in A, (H₁ ω - H₂ ω) ∂P = 0 := by
      rw [integral_sub i₁.integrableOn i₂.integrableOn, hint' A hAm hAinv, sub_self]
    have hpos : ∀ ω ∈ A, 0 < H₁ ω - H₂ ω := fun ω hω => sub_pos.2 hω
    have := (setIntegral_pos_iff_support_of_nonneg_ae (μ := P) (s := A)
      (f := fun ω => H₁ ω - H₂ ω) ?_ (i₁.sub i₂).integrableOn)
    · have hsupp : Function.support (fun ω => H₁ ω - H₂ ω) ∩ A = A :=
        inter_eq_right.2 fun ω hω => (hpos ω hω).ne'
      rw [hsupp, h0] at this
      have hA0 : P A = 0 := by
        by_contra hne
        exact (lt_irrefl (0 : ℝ)) (this.2 (pos_iff_ne_zero.2 hne))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω hω
      exact not_lt.1 hω
    · exact (ae_restrict_iff' hAm).2 (Eventually.of_forall fun ω hω => (hpos ω hω).le)
  filter_upwards [key h₁ h₂ int₁ int₂ hi₁ hi₂ hint,
    key h₂ h₁ int₂ int₁ hi₂ hi₁ fun A hA hAi => (hint A hA hAi).symm] with ω a b
  exact le_antisymm a b

/-- A measure-preserving `ℤ`-action. -/
structure ZAct1 (P : Measure Ω) where
  U : ℤ → Ω → Ω
  zero : ∀ ω, U 0 ω = ω
  add : ∀ a b ω, U a (U b ω) = U (a + b) ω
  mp : ∀ a, MeasurePreserving (U a) P P

namespace ZAct1

variable (A : ZAct1 P)

theorem iterate_one (n : ℕ) (ω : Ω) : (A.U 1)^[n] ω = A.U n ω := by
  induction n with
  | zero => simp [A.zero]
  | succ n ih => rw [iterate_succ_apply', ih, A.add]; push_cast; ring_nf

theorem iterate_neg_one (n : ℕ) (ω : Ω) : (A.U (-1))^[n] ω = A.U (-n) ω := by
  induction n with
  | zero => simp [A.zero]
  | succ n ih => rw [iterate_succ_apply', ih, A.add]; push_cast; ring_nf

theorem sum_forward (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.Ico (0 : ℤ) n, f (A.U j ω) = birkhoffSum (A.U 1) f n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ, ← ih, Nat.cast_succ,
      ← sum_Ico_consecutive_int _ (by positivity : (0 : ℤ) ≤ n) (by linarith),
      Ico_self_add_one_int, Finset.sum_singleton, A.iterate_one]

theorem sum_backward (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.Ico (-(n : ℤ)) 0, f (A.U j ω) =
      birkhoffSum (A.U (-1)) (fun ω => f (A.U (-1) ω)) n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [birkhoffSum_succ, ← ih, Nat.cast_succ,
      ← sum_Ico_consecutive_int _ (by linarith : -((n : ℤ) + 1) ≤ -n) (by linarith),
      show -((n : ℤ) + 1) = -n - 1 by ring,
      show Finset.Ico (-(n : ℤ) - 1) (-n) = {-(n : ℤ) - 1} by ext x; simp; omega,
      Finset.sum_singleton, A.iterate_neg_one, A.add, add_comm]
    ring_nf

/-- The signed cumulative sum. -/
noncomputable def cumSum (f : Ω → ℝ) (ω : Ω) (q : ℤ) : ℝ :=
  if 0 ≤ q then ∑ j ∈ Finset.Ico 0 q, f (A.U j ω) else -∑ j ∈ Finset.Ico q 0, f (A.U j ω)

theorem sum_Ico_eq_cumSum (f : Ω → ℝ) (ω : Ω) {p q : ℤ} (hpq : p ≤ q) :
    ∑ j ∈ Finset.Ico p q, f (A.U j ω) = A.cumSum f ω q - A.cumSum f ω p := by
  unfold cumSum
  by_cases hp : 0 ≤ p
  · rw [if_pos (hp.trans hpq), if_pos hp, ← sum_Ico_consecutive_int _ hp hpq]; ring
  · by_cases hq : 0 ≤ q
    · rw [if_pos hq, if_neg hp, ← sum_Ico_consecutive_int _ (not_le.1 hp).le hq]; ring
    · rw [if_neg hq, if_neg hp, ← sum_Ico_consecutive_int _ hpq (not_le.1 hq).le]; ring

/-- **Two-sided ergodic theorem over intervals**, uniform in the position of the interval. -/
theorem exists_limit_uniform [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) :
    ∃ F : Ω → ℝ, Measurable F ∧ (∀ ω, |F ω| ≤ B) ∧ (∀ᵐ ω ∂P, F (A.U 1 ω) = F ω) ∧
      (∀ S, MeasurableSet S → A.U 1 ⁻¹' S =ᵐ[P] S → ∫ ω in S, F ω ∂P = ∫ ω in S, f ω ∂P) ∧
      ∀ᵐ ω ∂P, ∀ η > 0, ∃ R : ℕ, ∀ D : ℕ, R ≤ D → ∀ p q : ℤ, -(D : ℤ) ≤ p → p ≤ q →
        q ≤ D → |∑ j ∈ Finset.Ico p q, f (A.U j ω) - (q - p) * F ω| ≤ η * D := by
  have hB0 : 0 ≤ B ∨ IsEmpty Ω := by
    by_cases h : Nonempty Ω
    · exact Or.inl ((abs_nonneg _).trans (hB h.some))
    · exact Or.inr (not_nonempty_iff.1 h)
  obtain ⟨F₁, hF₁m, hF₁B, hF₁c, hF₁i, hF₁int⟩ := exists_birkhoffLimit (A.mp 1) hf hB
  set g : Ω → ℝ := fun ω => f (A.U (-1) ω)
  have hgm : Measurable g := hf.comp (A.mp (-1)).measurable
  obtain ⟨F₂, hF₂m, hF₂B, hF₂c, hF₂i, hF₂int⟩ :=
    exists_birkhoffLimit (A.mp (-1)) hgm (fun ω => hB _)
  have hF₂i' : ∀ᵐ ω ∂P, F₂ (A.U 1 ω) = F₂ ω := by
    filter_upwards [(A.mp 1).quasiMeasurePreserving.ae hF₂i] with ω h
    rw [A.add] at h; simpa [A.zero] using h.symm
  have hinv : ∀ S, MeasurableSet S → A.U 1 ⁻¹' S =ᵐ[P] S → A.U (-1) ⁻¹' S =ᵐ[P] S := by
    intro S hS h
    have h' := (A.mp (-1)).quasiMeasurePreserving.preimage_ae_eq h
    rw [← preimage_comp] at h'
    have e : A.U 1 ∘ A.U (-1) = id := by funext ω; simp [A.add, A.zero]
    rw [e, preimage_id] at h'
    exact h'.symm
  have heq : F₁ =ᵐ[P] F₂ := by
    refine ae_eq_of_invariant (A.mp 1) hF₁m hF₂m hF₁B hF₂B hF₁i hF₂i' fun S hS hSi => ?_
    rw [hF₁int S hS hSi, hF₂int S hS (hinv S hS hSi)]
    have := setIntegral_comp_iterate (A.mp (-1)) hf hS (hinv S hS hSi) 1
    simpa using this.symm
  refine ⟨F₁, hF₁m, hF₁B, hF₁i, hF₁int, ?_⟩
  filter_upwards [hF₁c, hF₂c, heq] with ω h1 h2 h12
  intro η hη
  rcases hB0 with hB0 | hempty
  swap
  · exact (hempty.false ω).elim
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 h1 (η / 4) hη4
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 h2 (η / 4) hη4
  set N := max N₁ N₂
  have hcum : ∀ q : ℤ, |A.cumSum f ω q - q * F₁ ω| ≤ η / 4 * |(q : ℝ)| + 2 * B * N := by
    intro q
    by_cases hqN : (N : ℤ) ≤ |q|
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      unfold cumSum
      by_cases hq : 0 ≤ q
      · rw [if_pos hq]
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
        rw [sum_forward, birkhoffSum_eq_mul_average]
        have hn : N₁ ≤ n := by
          have : (N : ℤ) ≤ n := by simpa using hqN
          omega
        have := hN₁ n hn
        rw [Real.dist_eq] at this
        have e : (n : ℝ) * birkhoffAverage ℝ (A.U 1) f n ω - ((n : ℤ) : ℝ) * F₁ ω =
            n * (birkhoffAverage ℝ (A.U 1) f n ω - F₁ ω) := by push_cast; ring
        rw [e, abs_mul]
        simp only [Int.cast_natCast, Nat.abs_cast]
        rw [mul_comm (η / 4)]
        exact mul_le_mul_of_nonneg_left this.le (Nat.cast_nonneg n)
      · rw [if_neg hq]
        obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (not_le.1 hq).le
        subst hn
        rw [sum_backward, birkhoffSum_eq_mul_average]
        have hn : N₂ ≤ n := by
          have : (N : ℤ) ≤ n := by simpa using hqN
          omega
        have := hN₂ n hn
        rw [Real.dist_eq] at this
        rw [h12]
        have e : -((n : ℝ) * birkhoffAverage ℝ (A.U (-1)) g n ω) - ((-(n : ℤ) : ℤ) : ℝ) * F₂ ω =
            -((n : ℝ) * (birkhoffAverage ℝ (A.U (-1)) g n ω - F₂ ω)) := by push_cast; ring
        rw [e, abs_neg, abs_mul]
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
        rw [mul_comm (η / 4)]
        exact mul_le_mul_of_nonneg_left this.le (Nat.cast_nonneg n)
    · push Not at hqN
      have hq : |(q : ℝ)| ≤ N := by
        have : |q| ≤ N := hqN.le
        exact_mod_cast this
      have hS : |A.cumSum f ω q| ≤ B * |(q : ℝ)| := by
        unfold cumSum
        split_ifs with h0
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun j _ => hB _).trans (le_of_eq ?_)
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, sub_zero, mul_comm]
          congr 1
          rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ q)]
          exact_mod_cast Int.toNat_of_nonneg h0
        · rw [abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun j _ => hB _).trans (le_of_eq ?_)
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, zero_sub, mul_comm]
          congr 1
          rw [abs_of_neg (by exact_mod_cast not_le.1 h0 : (q : ℝ) < 0)]
          have := Int.toNat_of_nonneg (show 0 ≤ -q by omega)
          have h' : (((-q).toNat : ℤ) : ℝ) = ((-q : ℤ) : ℝ) := by rw [this]
          push_cast at h'
          exact h'
      calc |A.cumSum f ω q - q * F₁ ω| ≤ |A.cumSum f ω q| + |(q : ℝ) * F₁ ω| := abs_sub _ _
        _ ≤ B * N + N * B := by
            rw [abs_mul]
            gcongr
            · exact hS.trans (mul_le_mul_of_nonneg_left hq hB0)
            · exact hF₁B ω
        _ ≤ η / 4 * |(q : ℝ)| + 2 * B * N := by
            have := mul_nonneg hη4.le (abs_nonneg (q : ℝ)); linarith
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (8 * B * N / η)
  refine ⟨R₀, fun D hD p q hp hpq hq => ?_⟩
  have hDr : 8 * B * N / η ≤ D := hR₀.trans (by exact_mod_cast hD)
  have hpD : |(p : ℝ)| ≤ D := by
    have : |p| ≤ D := abs_le.2 ⟨hp, hpq.trans hq⟩
    exact_mod_cast this
  have hqD : |(q : ℝ)| ≤ D := by
    have : |q| ≤ D := abs_le.2 ⟨hp.trans hpq, hq⟩
    exact_mod_cast this
  rw [A.sum_Ico_eq_cumSum f ω hpq]
  have e : A.cumSum f ω q - A.cumSum f ω p - (q - p) * F₁ ω =
      (A.cumSum f ω q - q * F₁ ω) - (A.cumSum f ω p - p * F₁ ω) := by ring
  rw [e]
  have h8 : 8 * B * N ≤ η * D := by have := (div_le_iff₀ hη).1 hDr; linarith
  calc _ ≤ |A.cumSum f ω q - q * F₁ ω| + |A.cumSum f ω p - p * F₁ ω| := abs_sub _ _
    _ ≤ (η / 4 * |(q : ℝ)| + 2 * B * N) + (η / 4 * |(p : ℝ)| + 2 * B * N) := by
        gcongr
        · exact hcum q
        · exact hcum p
    _ ≤ η * D := by
        have h1 : η / 4 * |(q : ℝ)| ≤ η / 4 * D := mul_le_mul_of_nonneg_left hqD (by positivity)
        have h2 : η / 4 * |(p : ℝ)| ≤ η / 4 * D := mul_le_mul_of_nonneg_left hpD (by positivity)
        linarith

end ZAct1

end StochHomog
