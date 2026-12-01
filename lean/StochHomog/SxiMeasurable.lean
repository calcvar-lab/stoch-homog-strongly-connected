import StochHomog.LpDiff
import StochHomog.HomogTheorem
import StochHomog.Lemma314
import Homogenization.MeasureLimit
import StochHomog.CitedZLipschitz

/-!
# Measurability of `ω ↦ 𝒮^ξ(A)(ω)` (the footnote in the proof of Theorem 3.16)

The article: by (I₃) and Hölder's inequality, `φ ↦ ∫_A W(ω,y,ξ+∇φ) 𝟙_{E(ω)} dy` is continuous on
`W^{1,p}_0(A)`; as `W^{1,p}_0(A)` is separable, `𝒮^ξ(A)(ω)` is an infimum over a countable dense
set `𝒟_A` independent of `ω`; each term is measurable in `ω` by Fubini, since `W` is a random
integrand and `E` is measurable.

* `lintegral_lip_le_add` / `tendsto_lip_remainder`: the continuity estimate — only the upper
  semicontinuity along `∇φₙ → ∇φ` in `Lᵖ(A)` is needed;
* `exists_countable_W1p0ae_dense`: a countable `𝒟_A ⊆ W^{1,p}_0(A)` whose gradients are dense
  (`Lᵖ(A)` is second countable);
* `aemeasurable_Sxi`: the measurability, for any random integrand `V` (jointly measurable in
  `(ω,x,ξ)`) satisfying the estimate (I₃) a.s. and a measurable random set `E`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

/-- `(L(1 + a^{p-1} + b^{p-1}))^q ≤ L^q 3^q (1 + a^p + b^p)` for `q = p/(p-1)`. -/
theorem rpow_conj_le {p L a b : ℝ} (hp : 1 < p) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (L * (1 + a ^ (p - 1) + b ^ (p - 1))) ^ (p.conjExponent) ≤
      L ^ p.conjExponent * 3 ^ p.conjExponent * (1 + a ^ p + b ^ p) := by
  set q := p.conjExponent
  have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hpq : (p - 1) * q = p := by
    simp only [q, Real.conjExponent]; field_simp [show p - 1 ≠ 0 by linarith]
  have hp1 : 0 ≤ p - 1 := by linarith
  set M := max 1 (max (a ^ (p - 1)) (b ^ (p - 1)))
  have hM : 1 + a ^ (p - 1) + b ^ (p - 1) ≤ 3 * M := by
    have h1 := le_max_left 1 (max (a ^ (p - 1)) (b ^ (p - 1)))
    have h2 := le_max_left (a ^ (p - 1)) (b ^ (p - 1))
    have h3 := le_max_right (a ^ (p - 1)) (b ^ (p - 1))
    have h4 := le_max_right 1 (max (a ^ (p - 1)) (b ^ (p - 1)))
    linarith
  have hMq : M ^ q ≤ 1 + a ^ p + b ^ p := by
    have hap : (a ^ (p - 1)) ^ q = a ^ p := by rw [← Real.rpow_mul ha, hpq]
    have hbp : (b ^ (p - 1)) ^ q = b ^ p := by rw [← Real.rpow_mul hb, hpq]
    have h0a : 0 ≤ a ^ p := by positivity
    have h0b : 0 ≤ b ^ p := by positivity
    rcases max_choice 1 (max (a ^ (p - 1)) (b ^ (p - 1))) with h | h <;> simp only [M, h]
    · rw [Real.one_rpow]; linarith
    · rcases max_choice (a ^ (p - 1)) (b ^ (p - 1)) with h' | h' <;> rw [h']
      · rw [hap]; linarith
      · rw [hbp]; linarith
  calc (L * (1 + a ^ (p - 1) + b ^ (p - 1))) ^ q ≤ (L * (3 * M)) ^ q := by gcongr
    _ = L ^ q * 3 ^ q * M ^ q := by
        rw [Real.mul_rpow hL (by positivity), Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ L ^ q * 3 ^ q * (1 + a ^ p + b ^ p) := by gcongr

/-- The remainder of the estimate (I₃) tends to `0` when `Gₙ → G` in `Lᵖ(A)` (Hölder). -/
theorem tendsto_lip_remainder {p : ℝ} (hp : 1 ≤ p) {A : Set (Sp N)} (hAf : volume A ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L) (ξ : Mat m N) {G : ℕ → Sp N → Mat m N} {G₀ : Sp N → Mat m N}
    (hGm : ∀ n, Measurable (G n)) (hG₀m : Measurable G₀)
    (hG₀ : MemLp G₀ (ENNReal.ofReal p) (volume.restrict A))
    (hconv : Tendsto (fun n => eLpNorm (G n - G₀) (ENNReal.ofReal p) (volume.restrict A))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y in A, ENNReal.ofReal (L * ‖G n y - G₀ y‖ *
      (1 + ‖ξ + G n y‖ ^ (p - 1) + ‖ξ + G₀ y‖ ^ (p - 1)))) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ≥0∞,
      e = fun n => eLpNorm (G n - G₀) (ENNReal.ofReal p) (volume.restrict A) := ⟨_, rfl⟩
  rw [← he] at hconv
  have hen : ∀ n, e n = eLpNorm (G n - G₀) (ENNReal.ofReal p) (volume.restrict A) := fun n => by
    rw [he]
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- `p = 1`
    subst hp1
    have heq : ∀ n, ∫⁻ y in A, ENNReal.ofReal (L * ‖G n y - G₀ y‖ *
        (1 + ‖ξ + G n y‖ ^ ((1 : ℝ) - 1) + ‖ξ + G₀ y‖ ^ ((1 : ℝ) - 1))) =
        ENNReal.ofReal (3 * L) * e n := fun n => by
      rw [hen n]
      simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]
      rw [← lintegral_const_mul _ ((hGm n).sub hG₀m).enorm]
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), Pi.sub_apply]
      congr 1; ring
    simp_rw [heq]
    have := ENNReal.Tendsto.const_mul hconv (Or.inr (ENNReal.ofReal_ne_top (r := 3 * L)))
    simpa using this
  -- `p > 1`
  set q := p.conjExponent
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  set Kc : ℝ≥0∞ := ENNReal.ofReal (L ^ q * 3 ^ q)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ≥0∞,
      M = eLpNorm (fun y => ξ + G₀ y) (ENNReal.ofReal p) (volume.restrict A) := ⟨_, rfl⟩
  have hM : M ≠ ⊤ := by rw [hMdef]; exact ((memLp_const ξ).add hG₀).eLpNorm_ne_top
  set c₀ : ℝ≥0∞ := volume.restrict A univ
  have hc₀ : c₀ ≠ ⊤ := measure_ne_top _ _
  set T : ℝ≥0∞ → ℝ≥0∞ := fun t => t * (Kc * (c₀ + (M + t) ^ p + M ^ p)) ^ (1 / q)
  have hT : Tendsto (fun n => T (e n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (Kc * (c₀ + (M + e n) ^ p + M ^ p)) ^ (1 / q)) atTop
        (𝓝 ((Kc * (c₀ + (M + 0) ^ p + M ^ p)) ^ (1 / q))) := by
      have hcont : Continuous fun t : ℝ≥0∞ => (M + t) ^ p :=
        ENNReal.continuous_rpow_const.comp (continuous_const.add continuous_id)
      have h1 := ((hcont.tendsto 0).comp hconv)
      have h1' := ENNReal.Tendsto.const_mul ((tendsto_const_nhds (x := c₀)).add h1 |>.add
        (tendsto_const_nhds (x := M ^ p))) (Or.inr (ENNReal.ofReal_ne_top (r := L ^ q * 3 ^ q)))
      exact ((ENNReal.continuous_rpow_const).tendsto _).comp h1'
    have hfin : (Kc * (c₀ + (M + 0) ^ p + M ^ p)) ^ (1 / q) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      rw [add_zero]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hc₀, ENNReal.rpow_ne_top_of_nonneg hp0.le hM⟩,
        ENNReal.rpow_ne_top_of_nonneg hp0.le hM⟩
    have := ENNReal.Tendsto.mul hconv (Or.inr hfin) h2 (Or.inr ENNReal.zero_ne_top)
    simpa [T] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le) fun n => ?_
  set f : Sp N → ℝ≥0∞ := fun y => ‖G n y - G₀ y‖ₑ
  set g : Sp N → ℝ≥0∞ := fun y => ENNReal.ofReal (L * (1 + ‖ξ + G n y‖ ^ (p - 1) + ‖ξ + G₀ y‖ ^ (p - 1)))
  have hfm : Measurable f := ((hGm n).sub hG₀m).enorm
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (measurable_const.add ((measurable_const.add (hGm n)).norm.pow_const _)).add
      ((measurable_const.add hG₀m).norm.pow_const _)
  have hfg : (fun y => ENNReal.ofReal (L * ‖G n y - G₀ y‖ *
      (1 + ‖ξ + G n y‖ ^ (p - 1) + ‖ξ + G₀ y‖ ^ (p - 1)))) = f * g := by
    funext y
    simp only [Pi.mul_apply, f, g]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1; ring
  rw [hfg]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hc hfm.aemeasurable hgm.aemeasurable).trans ?_
  have hf : (∫⁻ y in A, f y ^ p) ^ (1 / p) = e n := by
    simp only [f]
    rw [lintegral_enorm_rpow_eq_eLpNorm (fun y => G n y - G₀ y) hp0, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, hen n]
    rfl
  rw [hf]
  simp only [T]
  gcongr
  -- the bound on `∫ g^q`
  have hpt : ∀ y, g y ^ q ≤ Kc * (1 + ‖ξ + G n y‖ₑ ^ p + ‖ξ + G₀ y‖ₑ ^ p) := fun y => by
    simp only [g, Kc]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (rpow_conj_le hp1 hL (norm_nonneg _) (norm_nonneg _))
  have hn : ∫⁻ y in A, ‖ξ + G n y‖ₑ ^ p ≤ (M + e n) ^ p := by
    rw [lintegral_enorm_rpow_eq_eLpNorm (fun y => ξ + G n y) hp0]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    have hsplit : (fun y => ξ + G n y) = (fun y => ξ + G₀ y) + (G n - G₀) := by
      funext y; simp
    have h1 : AEStronglyMeasurable (fun y => ξ + G₀ y) (volume.restrict A) :=
      (measurable_const.add hG₀m).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (G n - G₀) (volume.restrict A) :=
      ((hGm n).sub hG₀m).aestronglyMeasurable
    have hadd := eLpNorm_add_le (f := fun y => ξ + G₀ y) (g := G n - G₀)
      (μ := volume.restrict A) (p := ENNReal.ofReal p) h1 h2 hp1'
    rw [hsplit, hMdef, hen n]
    exact hadd
  have h0 : ∫⁻ y in A, ‖ξ + G₀ y‖ₑ ^ p = M ^ p := by
    rw [hMdef]; exact lintegral_enorm_rpow_eq_eLpNorm _ hp0
  calc ∫⁻ y in A, g y ^ q ≤ ∫⁻ y in A, Kc * (1 + ‖ξ + G n y‖ₑ ^ p + ‖ξ + G₀ y‖ₑ ^ p) :=
        lintegral_mono hpt
    _ = Kc * (c₀ + (∫⁻ y in A, ‖ξ + G n y‖ₑ ^ p) + ∫⁻ y in A, ‖ξ + G₀ y‖ₑ ^ p) := by
        have hm0 : Measurable fun a => ‖ξ + G₀ a‖ₑ ^ p :=
          (measurable_const.add hG₀m).enorm.pow_const p
        have hmn : Measurable fun a => ‖ξ + G n a‖ₑ ^ p :=
          (measurable_const.add (hGm n)).enorm.pow_const p
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right (fun a => 1 + ‖ξ + G n a‖ₑ ^ p) hm0,
          lintegral_add_right (fun _ => (1 : ℝ≥0∞)) hmn, lintegral_one]
    _ ≤ Kc * (c₀ + (M + e n) ^ p + M ^ p) := by
        rw [h0]; exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl hn) le_rfl)

/-- **Upper semicontinuity** of `G ↦ ∫_A 𝟙_E V(y, ξ + G(y))` along `Lᵖ(A)` convergence, under
the estimate (I₃). -/
theorem liminf_lintegral_indicator_le {p : ℝ} (hp : 1 ≤ p) {A : Set (Sp N)} (hAf : volume A ≠ ⊤)
    {V : Sp N → Mat m N → ℝ≥0∞} {L : ℝ} (hL : 0 ≤ L)
    (hI3 : ∀ x ζ ζ', V x ζ ≤ V x ζ' +
      ENNReal.ofReal (L * ‖ζ - ζ'‖ * (1 + ‖ζ‖ ^ (p - 1) + ‖ζ'‖ ^ (p - 1))))
    (Ee : Set (Sp N)) (ξ : Mat m N) {G : ℕ → Sp N → Mat m N} {G₀ : Sp N → Mat m N}
    (hGm : ∀ n, Measurable (G n)) (hG₀m : Measurable G₀)
    (hG₀ : MemLp G₀ (ENNReal.ofReal p) (volume.restrict A))
    (hconv : Tendsto (fun n => eLpNorm (G n - G₀) (ENNReal.ofReal p) (volume.restrict A))
      atTop (𝓝 0)) :
    liminf (fun n => ∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G n y)) y) atTop ≤
      ∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G₀ y)) y := by
  set R : ℕ → Sp N → ℝ≥0∞ := fun n y => ENNReal.ofReal (L * ‖G n y - G₀ y‖ *
    (1 + ‖ξ + G n y‖ ^ (p - 1) + ‖ξ + G₀ y‖ ^ (p - 1)))
  have hRm : ∀ n, Measurable (R n) := fun n => by
    refine ENNReal.measurable_ofReal.comp ((measurable_const.mul ((hGm n).sub hG₀m).norm).mul ?_)
    exact (measurable_const.add ((measurable_const.add (hGm n)).norm.pow_const _)).add
      ((measurable_const.add hG₀m).norm.pow_const _)
  have hpt : ∀ n y, Ee.indicator (fun y => V y (ξ + G n y)) y ≤
      Ee.indicator (fun y => V y (ξ + G₀ y)) y + R n y := fun n y => by
    by_cases hy : y ∈ Ee
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      refine (hI3 y (ξ + G n y) (ξ + G₀ y)).trans (le_of_eq ?_)
      rw [show ξ + G n y - (ξ + G₀ y) = G n y - G₀ y by abel]
    · simp only [indicator_of_notMem hy, zero_add]; exact zero_le
  have hlim : Tendsto (fun n => (∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G₀ y)) y) +
      ∫⁻ y in A, R n y) atTop (𝓝 (∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G₀ y)) y)) := by
    have := (tendsto_const_nhds (x := ∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G₀ y)) y)).add
      (tendsto_lip_remainder hp hAf hL ξ hGm hG₀m hG₀ hconv)
    rwa [add_zero] at this
  refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq hlim.liminf_eq
  calc ∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G n y)) y
      ≤ ∫⁻ y in A, (Ee.indicator (fun y => V y (ξ + G₀ y)) y + R n y) := lintegral_mono (hpt n)
    _ = (∫⁻ y in A, Ee.indicator (fun y => V y (ξ + G₀ y)) y) + ∫⁻ y in A, R n y :=
        lintegral_add_right _ (hRm n)

/-- A countable family in `W^{1,p}_0(A)` whose gradients are dense in `Lᵖ(A)`. -/
theorem exists_countable_W1p0ae_dense {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (A : Set (Sp N)) :
    ∃ D ⊆ (W1p0ae (m := m) p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))), D.Countable ∧
      ∀ φ ∈ (W1p0ae (m := m) p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N))),
        ∃ φs : ℕ → (Sp N → Tgt m) × (Sp N → Mat m N), (∀ n, φs n ∈ D) ∧
          Tendsto (fun n => eLpNorm ((φs n).2 - φ.2) p (volume.restrict A)) atTop (𝓝 0) := by
  have : Fact (p ≠ ⊤) := ⟨hp⟩
  set W := (W1p0ae (m := m) p A : Set ((Sp N → Tgt m) × (Sp N → Mat m N)))
  set ψ : W → Lp (Mat m N) p (volume.restrict A) := fun φ => (φ.2.2.2.1.restrict A).toLp φ.1.2
  have hS : TopologicalSpace.IsSeparable (range ψ) := TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨c, hcS, hcc, hdense⟩ := hS.exists_countable_dense_subset
  have hpre : ∀ x : c, ∃ φ : W, ψ φ = x := fun x => hcS x.2
  choose pre hpre using hpre
  have : Countable c := hcc.to_subtype
  refine ⟨range fun x : c => (pre x).1, ?_, countable_range _, fun φ hφ => ?_⟩
  · rintro _ ⟨x, rfl⟩; exact (pre x).2
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense ⟨⟨φ, hφ⟩, rfl⟩)
  refine ⟨fun n => (pre ⟨xs n, hxs n⟩).1, fun n => ⟨_, rfl⟩, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at hlim
  refine hlim.congr fun n => ?_
  rw [show xs n = ψ (pre ⟨xs n, hxs n⟩) from (hpre ⟨xs n, hxs n⟩).symm]
  exact Lp.edist_toLp_toLp _ _ _ _

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Measurability of `𝒮^ξ(A)`** (footnote in the proof of Theorem 3.16): for a random integrand
`V` (measurable in `(ω,x,ξ)`) satisfying (I₃) a.s. and a measurable random set `E`,
`ω ↦ 𝒮^ξ(A)(ω)` is a.e. measurable. -/
theorem aemeasurable_Sxi {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (V : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hVm : Measurable fun q : Ω × Sp N × Mat m N => V q.1 q.2.1 q.2.2)
    (Ee : Ω → Set (Sp N)) (hEm : MeasurableSet {q : Ω × Sp N | q.2 ∈ Ee q.1}) {L : ℝ}
    (hL : 0 ≤ L)
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, V ω x ξ ≤ V ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))))
    (ξ : Mat m N) {A : Set (Sp N)} (hAb : Bornology.IsBounded A) :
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
  have hJm : ∀ φ ∈ D, Measurable fun ω => J ω φ := by
    intro φ hφ
    obtain ⟨G, hGm, hG⟩ := hmk φ (hDW hφ)
    have hF : Measurable fun q : Ω × Sp N =>
        {q : Ω × Sp N | q.2 ∈ Ee q.1}.indicator (fun q => V q.1 q.2 (ξ + G q.2)) q :=
      (hVm.comp (measurable_fst.prodMk (measurable_snd.prodMk
        (measurable_const.add (hGm.comp measurable_snd))))).indicator hEm
    have heq : (fun ω => J ω φ) = fun ω => ∫⁻ y in A,
        {q : Ω × Sp N | q.2 ∈ Ee q.1}.indicator (fun q => V q.1 q.2 (ξ + G q.2)) (ω, y) := by
      funext ω
      rw [hJcongr ω φ G hG]
      rfl
    rw [heq]
    exact hF.lintegral_prod_right'
  set f : Ω → ℝ≥0∞ := fun ω => ⨅ φ ∈ D, J ω φ
  have hfm : Measurable f := Measurable.biInf D hDc hJm
  refine ⟨f, hfm, ?_⟩
  filter_upwards [hI3] with ω h3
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

/-- `hSm` for Theorem 3.16: `W` a random integrand (measurable in `(ω,x,ξ)`) and (I₃). -/
theorem Sxi_aemeasurable_of_randomIntegrand {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {L : ℝ} (hL : 0 ≤ L)
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))) :
    ∀ ξ A, IsOpen A → Bornology.IsBounded A → AEMeasurable (Sxi p W (E S.toZAction H) ξ A) P :=
  fun ξ _ _ hAb => aemeasurable_Sxi hp W hWj _ (measurableSet_graph_E S hH1) hL hI3 ξ hAb

/-- The sections of a random integrand are measurable. -/
theorem measurable_uncurry_of_randomIntegrand {W : Ω → Sp N → Mat m N → ℝ≥0∞}
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2) (ω : Ω) :
    Measurable (uncurry (W ω)) :=
  hWj.comp (measurable_const.prodMk measurable_id)

/-- **Theorem 3.16** (`MainHomogenizatioN-TheoreM1`) for a random integrand `W` in the sense of
the article (measurable in `(ω,x,ξ)`): the hypothesis `hSm` is discharged
(`Sxi_aemeasurable_of_randomIntegrand`). -/
theorem stochasticHomogenization_of_randomIntegrand [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞)
    (hWj : Measurable fun q : Ω × Sp N × Mat m N => W q.1 q.2.1 q.2.2)
    {α β L : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hI2 : ∀ᵐ ω ∂P, ∀ x ξ, W ω x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, W ω x ξ ≤ W ω x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1)))) :
    (∀ᵐ ω ∂P,
      GammaConvergesOe (intEnergy (p := p) (Wscaled W ω) (Oeps O S.toZAction H ω))
        (fun u : W1p N m p O =>
          ∫⁻ x in O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x (u.grad x)) ∧
      ∀ ξ, ∀ x ∈ O, ∀ y ∈ O, HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) y ξ) ∧
    ∀ ξ, ∀ᵐ ω ∂P, ∀ x ∈ O,
      HupperLim p (Wscaled W ω) (Oeps O S.toZAction H ω) x ξ =
        ENNReal.ofReal (Whom p S H W ξ ω) :=
  stochasticHomogenization hAK hp hCE hBL hOo hOb hR citedMeasureLimit_holds
    (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W
    (measurable_uncurry_of_randomIntegrand hWj) hα hβ hL hI0 hI1 hI2 hI3
    (Sxi_aemeasurable_of_randomIntegrand hp S hH1 W hWj hL hI3)

/-! ### Theorem 3.19 when `𝒵W` is a random integrand -/

/-- If `𝒵W` is a random integrand (measurable in `(ω,x,ξ)`), then `hZm` holds. -/
theorem Zenv_measurableEnough_of_randomIntegrand {W : Ω → Sp N → Mat m N → ℝ≥0∞}
    (hZj : Measurable fun q : Ω × Sp N × Mat m N => Zenv (W q.1) q.2.1 q.2.2) (ω : Ω) (ε : ℝ) :
    MeasurableEnough (Zenv (Wscaled W ω ε)) := by
  refine measurableEnough_of_measurable ?_
  have h : Measurable fun q : Sp N × Mat m N => Zenv (W ω) (ε⁻¹ • q.1) q.2 :=
    hZj.comp (measurable_const.prodMk ((measurable_const_smul ε⁻¹).comp measurable_fst |>.prodMk
      measurable_snd))
  exact h

/-- **Theorem 3.19** (`Stochastic-Homog-Theorem`) when `W` and `𝒵W` are random integrands (the
condition under which the article's footnote proves the measurability of `𝒮^ξ(A)`): the
hypotheses `hSm`, `hZm` are discharged, as well as `CitedZLipschitz`, `CitedMeasureLimit`,
`CitedLpDifferentiability` (proved). -/
theorem stochasticHomogenizationSingular_of_randomIntegrand [NeZero N] [IsProbabilityMeasure P]
    (hAK : CitedSubadditiveErgodic.{u} N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    (hRel : CitedSingularRelaxation N m p)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hR : CitedRellich (m := m) p O)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    (W : Ω → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ω, Measurable (uncurry (W ω)))
    (hZj : Measurable fun q : Ω × Sp N × Mat m N => Zenv (W q.1) q.2.1 q.2.2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hI0 : ∀ᵐ ω ∂P, ∀ z x ξ, W ω (x + zcast z) ξ = W (S.T z ω) x ξ)
    (hI1 : ∀ᵐ ω ∂P, ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ω x ξ)
    (hIZ2 : ∀ᵐ ω ∂P, ∀ x ξ, Zenv (W ω) x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (hI4 : ∀ᵐ ω ∂P, ∃ lam, InClassLambda lam ∧ LambdaContinuity (W ω) lam) :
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
  have hZL : CitedZLipschitz N m p := citedZLipschitz Fact.out hp
  obtain ⟨L, hL, hLip⟩ := hZL β hβ.le
  have hI3 : ∀ᵐ ω ∂P, ∀ x ξ ζ, Zenv (W ω) x ξ ≤ Zenv (W ω) x ζ +
      ENNReal.ofReal (L * ‖ξ - ζ‖ * (1 + ‖ξ‖ ^ (p.toReal - 1) + ‖ζ‖ ^ (p.toReal - 1))) :=
    hIZ2.mono fun ω h => hLip (W ω) (hWm ω) h
  exact stochasticHomogenizationSingular hAK hp hCE hBL hRel hZL hOo hOb hR
    citedMeasureLimit_holds (citedLpDifferentiability Fact.out hp hOo) S hHY hH0 hH1 W hWm hα hβ
    hI0 hI1 hIZ2 hI4
    (Sxi_aemeasurable_of_randomIntegrand hp S hH1 (fun ω => Zenv (W ω)) hZj hL hI3)
    (Eventually.of_forall (Zenv_measurableEnough_of_randomIntegrand hZj))

end StochHomog
