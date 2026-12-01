import StochHomog.Compactness

/-!
# Convergence of minimum problems (Proposition 2.11)

Formalization of Proposition `Prop-Gamma-Cvg-Cvg-infimum` (Proposition 2.11), for a fixed
realization `ω`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- The Euclidean scalar product `a · b` on `ℝᵐ`. -/
def dot (a b : Tgt m) : ℝ := ∑ i, a i * b i

theorem nnnorm_dot_le (a b : Tgt m) : ‖dot a b‖₊ ≤ (m : ℝ≥0) * ‖a‖₊ * ‖b‖₊ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mul, NNReal.coe_mul, coe_nnnorm, coe_nnnorm,
    NNReal.coe_natCast, dot]
  calc ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i * b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (norm_nonneg _)
          (norm_nonneg _)
    _ = m * ‖a‖ * ‖b‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem dot_sub_right (a b c : Tgt m) : dot a (b - c) = dot a b - dot a c := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem continuous_dot : Continuous fun x : Tgt m × Tgt m => dot x.1 x.2 := by
  unfold dot; fun_prop

/-- The linear form `u ↦ ∫_S f · u`. -/
noncomputable def lin (f : Sp N → Tgt m) (S : Set (Sp N)) (u : Sp N → Tgt m) : ℝ :=
  ∫ x in S, dot (f x) (u x)

/-- Hölder's inequality for `x ↦ f(x) · g(x)`. -/
theorem eLpNorm_dot_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {μ : Measure (Sp N)}
    {f g : Sp N → Tgt m} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => dot (f x) (g x)) 1 μ ≤ (m : ℝ≥0) * eLpNorm f q μ * eLpNorm g p μ :=
  eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm hf hg dot m
    (Eventually.of_forall fun _ => nnnorm_dot_le _ _)

theorem integrable_dot {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {μ : Measure (Sp N)}
    {f g : Sp N → Tgt m} (hf : MemLp f q μ) (hg : MemLp g p μ) :
    Integrable (fun x => dot (f x) (g x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => dot (f x) (g x)) μ :=
    continuous_dot.comp_aestronglyMeasurable (hf.1.prodMk hg.1)
  rw [← memLp_one_iff_integrable]
  refine ⟨hmeas, (eLpNorm_dot_le (p := p) (q := q) hf.1 hg.1).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hf.2) hg.2

/-- **Step 1 of the proof of Proposition 2.11**, eq. (2.21), along a general filter: if
`v_i → v` in `Lᵖ(O_{ε_i},O)` with `ε_i → 0⁺`, then `∫_{O_{ε_i}} h · v_i → ϱ ∫_O h · v` for every
`h ∈ L^q(O;ℝᵐ)`. -/
theorem tendsto_lin' {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {O : Set (Sp N)}
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    {h : Sp N → Tgt m} (hh : MemLp h q (volume.restrict O))
    {u : ι → Sp N → Tgt m} (hu : ∀ i, MemLp (u i) p (volume.restrict (Oe (ε i))))
    {v : Sp N → Tgt m} (hv : MemLp v p (volume.restrict O))
    (huv : Tendsto (fun i => eLpNorm (u i - v) p (volume.restrict (Oe (ε i)))) l (𝓝 0)) :
    Tendsto (fun i => lin h (Oe (ε i)) (u i)) l (𝓝 (ϱ * lin h O v)) := by
  have hmono : ∀ e, volume.restrict (Oe e) ≤ volume.restrict O :=
    fun e => Measure.restrict_mono (hsub e) le_rfl
  -- `∫_{O_ε} h · v → ϱ ∫_O h · v` by `(C₁^ω)`
  have h1 : Tendsto (fun i => lin h (Oe (ε i)) v) l (𝓝 (ϱ * lin h O v)) :=
    (hD.2.2 _ (integrable_dot hh hv)).comp hε
  -- `|∫_{O_ε} h · (u_ε - v)| ≤ m ‖h‖_{L^q(O)} ‖u_ε - v‖_{Lᵖ(O_ε)} → 0`
  have h2 : Tendsto (fun i => lin h (Oe (ε i)) (u i) - lin h (Oe (ε i)) v) l (𝓝 0) := by
    have hbound : ∀ i, ‖lin h (Oe (ε i)) (u i) - lin h (Oe (ε i)) v‖ₑ ≤
        (m : ℝ≥0) * eLpNorm h q (volume.restrict O) *
          eLpNorm (u i - v) p (volume.restrict (Oe (ε i))) := by
      intro i
      have hhε := hh.mono_measure (hmono (ε i))
      have hvε := hv.mono_measure (hmono (ε i))
      have hdiff : lin h (Oe (ε i)) (u i) - lin h (Oe (ε i)) v =
          ∫ x in Oe (ε i), dot (h x) ((u i - v) x) := by
        rw [lin, lin, ← integral_sub (integrable_dot hhε (hu i)) (integrable_dot hhε hvε)]
        simp only [dot_sub_right, Pi.sub_apply]
      rw [hdiff]
      calc ‖∫ x in Oe (ε i), dot (h x) ((u i - v) x)‖ₑ
          ≤ ∫⁻ x in Oe (ε i), ‖dot (h x) ((u i - v) x)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = eLpNorm (fun x => dot (h x) ((u i - v) x)) 1 (volume.restrict (Oe (ε i))) :=
            (eLpNorm_one_eq_lintegral_enorm (f := fun x => dot (h x) ((u i - v) x))).symm
        _ ≤ (m : ℝ≥0) * eLpNorm h q (volume.restrict (Oe (ε i))) *
              eLpNorm (u i - v) p (volume.restrict (Oe (ε i))) :=
            eLpNorm_dot_le (p := p) (q := q) hhε.1 ((hu i).1.sub hvε.1)
        _ ≤ _ := by gcongr; exact hsub (ε i)
    have hC : (m : ℝ≥0) * eLpNorm h q (volume.restrict O) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hh.2.ne
    have hlim : Tendsto (fun i => (m : ℝ≥0) * eLpNorm h q (volume.restrict O) *
        eLpNorm (u i - v) p (volume.restrict (Oe (ε i)))) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul huv (Or.inr hC)
    have henorm : Tendsto (fun i => ‖lin h (Oe (ε i)) (u i) - lin h (Oe (ε i)) v‖ₑ) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hbound
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henorm
    simpa [Function.comp_def, toReal_enorm] using this
  simpa using h2.add h1

/-- **Step 1 of the proof of Proposition 2.11**, eq. (2.21): if `v_ε → v` in `Lᵖ(O_ε,O)` then
`∫_{O_ε} h · v_ε → ϱ ∫_O h · v` for every `h ∈ L^q(O;ℝᵐ)`. -/
theorem tendsto_lin {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {O : Set (Sp N)}
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    {h : Sp N → Tgt m} (hh : MemLp h q (volume.restrict O))
    {u : ℝ → Sp N → Tgt m} (hu : ∀ ε, MemLp (u ε) p (volume.restrict (Oe ε)))
    {v : Sp N → Tgt m} (hv : MemLp v p (volume.restrict O)) (huv : LpConv p Oe u v) :
    Tendsto (fun ε => lin h (Oe ε) (u ε)) (𝓝[>] 0) (𝓝 (ϱ * lin h O v)) :=
  tendsto_lin' (q := q) hsub hD (ε := id) tendsto_id hh hu hv huv

/-- The mean value `⨍_S u` of `u : ℝᴺ → ℝᵐ` on `S`. -/
noncomputable def meanOn (S : Set (Sp N)) (u : Sp N → Tgt m) : Tgt m :=
  fun j => (volume S).toReal⁻¹ * ∫ x in S, u x j

/-- The `j`-th canonical vector of `ℝᵐ`, as a constant function. -/
def ej (j : Fin m) : Sp N → Tgt m := fun _ => Pi.single j 1

theorem dot_single (j : Fin m) (b : Tgt m) : dot (Pi.single j 1) b = b j := by
  simp [dot, Pi.single_apply]

/-- **Step 1 of the proof of Proposition 2.11**, eq. (2.18), along a general filter: if `v_i → v`
in `Lᵖ(O_{ε_i},O)` with `ε_i → 0⁺`, then `⨍_{O_{ε_i}} v_i → ⨍_O v`. -/
theorem tendsto_meanOn' {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {O : Set (Sp N)}
    (hOfin : volume O ≠ ⊤) (hOpos : volume O ≠ 0) {Oe : ℝ → Set (Sp N)}
    (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} (hε : Tendsto ε l (𝓝[>] 0))
    {u : ι → Sp N → Tgt m} (hu : ∀ i, MemLp (u i) p (volume.restrict (Oe (ε i))))
    {v : Sp N → Tgt m} (hv : MemLp v p (volume.restrict O))
    (huv : Tendsto (fun i => eLpNorm (u i - v) p (volume.restrict (Oe (ε i)))) l (𝓝 0)) :
    Tendsto (fun i => meanOn (Oe (ε i)) (u i)) l (𝓝 (meanOn O v)) := by
  have : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hOfin.lt_top⟩
  rw [tendsto_pi_nhds]
  intro j
  have hj : Tendsto (fun i => ∫ x in Oe (ε i), u i x j) l (𝓝 (ϱ * ∫ x in O, v x j)) := by
    have := tendsto_lin' (q := q) hsub hD hε (h := ej j) (memLp_const _) hu hv huv
    simpa [lin, ej, dot_single] using this
  have hvol : Tendsto (fun i => (volume (Oe (ε i))).toReal) l
      (𝓝 (ϱ * (volume O).toReal)) := by
    have := (hD.2.2 (fun _ => (1 : ℝ)) (integrableOn_const hOfin)).comp hε
    simpa [measureReal_def, Function.comp_def] using this
  have hpos : ϱ * (volume O).toReal ≠ 0 :=
    mul_ne_zero hD.1.ne' (ENNReal.toReal_pos hOpos hOfin).ne'
  have := (hvol.inv₀ hpos).mul hj
  simp only [meanOn]
  convert this using 2
  have hϱ0 : ϱ ≠ 0 := hD.1.ne'
  field_simp

/-- **Step 1 of the proof of Proposition 2.11**, eq. (2.18): if `v_ε → v` in `Lᵖ(O_ε,O)` then
`⨍_{O_ε} v_ε → ⨍_O v`. -/
theorem tendsto_meanOn {p q : ℝ≥0∞} [ENNReal.HolderConjugate q p] {O : Set (Sp N)}
    (hOfin : volume O ≠ ⊤) (hOpos : volume O ≠ 0) {Oe : ℝ → Set (Sp N)}
    (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ} (hD : HasDensity O Oe ϱ)
    {u : ℝ → Sp N → Tgt m} (hu : ∀ ε, MemLp (u ε) p (volume.restrict (Oe ε)))
    {v : Sp N → Tgt m} (hv : MemLp v p (volume.restrict O)) (huv : LpConv p Oe u v) :
    Tendsto (fun ε => meanOn (Oe ε) (u ε)) (𝓝[>] 0) (𝓝 (meanOn O v)) :=
  tendsto_meanOn' (q := q) hOfin hOpos hsub hD (ε := id) tendsto_id hu hv huv

end StochHomog
