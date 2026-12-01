import StochHomog.Assembly

/-!
# Weak sequential compactness in `Lᵖ`, `1 < p < ∞`

Mathlib has neither the duality `(L^q)' = Lᵖ` nor the weak compactness of bounded sets of `Lᵖ`.
We prove what is needed for the Rellich–Kondrachov theorem with a `W^{1,p}` limit (`p > 1`):

* `exists_weak_limit_L2`: a countable family of bounded sequences of `L²(O)` has a common
  subsequence converging weakly in `L²(O)` (sequential Banach–Alaoglu theorem in the weak dual of
  the separable Hilbert space `L²(O)`, Riesz representation, countable product of compact
  metrizable spaces);
* `exists_weak_limit_Lp`: a bounded sequence of `Lᵖ(O)`, `1 < p < ∞`, has a subsequence
  converging weakly against bounded functions to some `G` with `‖G‖_p ≤ liminf`-bound (truncation
  at levels `k`, weak `L²` limits of the truncations, `L¹`-Cauchy property from the uniform
  integrability `∫_{|g|>k} |g| ≤ Mᵖ k^{1-p}`, and the bound on `‖G‖_p` by testing against
  truncations of `|G|^{p-2}G`).
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal InnerProductSpace

namespace StochHomog

open Homogenization

variable {N : ℕ}

/-- **Weak sequential compactness in `L²(O)`** for a countable family of bounded sequences. -/
theorem exists_weak_limit_L2 {O : Set (Sp N)} (g : ℕ → ℕ → Sp N → ℝ)
    (hg : ∀ k n, MemLp (g k n) 2 (volume.restrict O)) (R : ℕ → ℝ)
    (hR : ∀ k n, eLpNorm (g k n) 2 (volume.restrict O) ≤ ENNReal.ofReal (R k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y : ℕ → Sp N → ℝ,
      (∀ k, MemLp (Y k) 2 (volume.restrict O)) ∧
      ∀ k (ψ : Sp N → ℝ), MemLp ψ 2 (volume.restrict O) →
        Tendsto (fun n => ∫ x in O, g k (φ n) x * ψ x) atTop (𝓝 (∫ x in O, Y k x * ψ x)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  set μ := volume.restrict O
  set H := Lp ℝ 2 μ
  set x : ℕ → ℕ → H := fun k n => (hg k n).toLp _
  set Λ : ℕ → ℕ → WeakDual ℝ H := fun k n =>
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H (x k n))
  set K : ℕ → Set (WeakDual ℝ H) := fun k =>
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) (max (R k) 0)
  have hKc : ∀ k, IsCompact (K k) := fun k => WeakDual.isCompact_closedBall _ _
  have hΛK : ∀ k n, Λ k n ∈ K k := fun k n => by
    simp only [K, Λ, mem_preimage, LinearEquiv.apply_symm_apply, mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    have h1 : ‖x k n‖ = (eLpNorm (g k n) 2 μ).toReal := Lp.norm_toLp _ _
    rw [h1]
    refine (ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ((hR k n).trans ?_))
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  -- the countable product of the compact metrizable balls
  have : ∀ k, CompactSpace (K k) := fun k => isCompact_iff_compactSpace.1 (hKc k)
  have : ∀ k, TopologicalSpace.MetrizableSpace (K k) := fun k =>
    WeakDual.metrizable_of_isCompact ℝ H (K k) (hKc k)
  set s : ℕ → (∀ k, K k) := fun n k => ⟨Λ k n, hΛK k n⟩
  obtain ⟨L, -, φ, hφ, hlim⟩ := (isCompact_univ (X := ∀ k, K k)).isSeqCompact
    (fun n => mem_univ (s n))
  refine ⟨φ, hφ, fun k y => (InnerProductSpace.toDual ℝ H).symm
    (WeakDual.toStrongDual (L k : WeakDual ℝ H)) y, fun k => Lp.memLp _, ?_⟩
  intro k ψ hψ
  -- componentwise weak-* convergence, evaluated at `ψ`
  have hk : Tendsto (fun n => (Λ k (φ n) : WeakDual ℝ H)) atTop (𝓝 (L k : WeakDual ℝ H)) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_apply k).tendsto _ |>.comp hlim)
  have hev := ((WeakDual.eval_continuous (hψ.toLp _)).tendsto _).comp hk
  have e1 : ∀ n, (Λ k (φ n)) (hψ.toLp _) = ∫ x in O, g k (φ n) x * ψ x := fun n => by
    show (InnerProductSpace.toDual ℝ H (x k (φ n))) (hψ.toLp _) = _
    rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg k (φ n)).coeFn_toLp, hψ.coeFn_toLp] with y h1 h2
    simp [x, h1, h2, mul_comm]
  have e2 : (L k : WeakDual ℝ H) (hψ.toLp _) = ∫ x in O,
      ((InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (L k : WeakDual ℝ H))) x
        * ψ x := by
    set Yk := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (L k : WeakDual ℝ H))
    have : WeakDual.toStrongDual (L k : WeakDual ℝ H) = InnerProductSpace.toDual ℝ H Yk := by
      simp [Yk]
    show (WeakDual.toStrongDual (L k : WeakDual ℝ H)) (hψ.toLp _) = _
    rw [this, InnerProductSpace.toDual_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with y h2
    simp [h2, mul_comm]
  simp_rw [Function.comp_def, e1] at hev
  rwa [e2] at hev

/-! ### Elementary estimates -/

theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f ψ : α → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C) (hf : ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤) :
    |∫ x, f x * ψ x ∂μ| ≤ C * (∫⁻ x, ‖f x‖ₑ ∂μ).toReal := by
  have h1 := norm_integral_le_lintegral_norm (μ := μ) (fun x => f x * ψ x)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  gcongr
  · exact (Real.norm_eq_abs _).le.trans (hψ x)
  · exact (ofReal_norm _).le

/-- The truncation `t ↦ max (-c) (min t c)`. -/
def clip (c t : ℝ) : ℝ := max (-c) (min t c)

theorem abs_clip_le {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : |clip c t| ≤ c := by
  simp only [clip, abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem abs_sub_clip_le {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (t : ℝ) :
    |t - clip c t| ≤ c ^ (1 - p) * |t| ^ p := by
  have key : ∀ s : ℝ, c ≤ s → s ≤ c ^ (1 - p) * s ^ p := fun s hs => by
    have hs0 : 0 < s := hc.trans_le hs
    have h1 : s ^ (1 - p) ≤ c ^ (1 - p) :=
      Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith) (mem_Ioi.2 hc) (mem_Ioi.2 hs0) hs
    calc s = s ^ (1 - p) * s ^ p := by
          rw [← Real.rpow_add hs0, sub_add_cancel, Real.rpow_one]
      _ ≤ c ^ (1 - p) * s ^ p := by gcongr
  rcases le_or_gt |t| c with h | h
  · have : clip c t = t := by
      simp only [clip]; rw [abs_le] at h
      rw [min_eq_left h.2, max_eq_right h.1]
    rw [this, sub_self, abs_zero]; positivity
  · rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h
      have : clip c t = c := by
        simp only [clip]; rw [min_eq_right h.le, max_eq_right (by linarith)]
      rw [this, abs_of_nonneg (by linarith), abs_of_nonneg ht]
      linarith [key t h.le]
    · rw [abs_of_neg ht] at h
      have : clip c t = -c := by
        simp only [clip]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [this, abs_of_neg (by linarith), abs_of_neg ht]
      linarith [key (-t) h.le]

theorem measurable_clip (c : ℝ) : Measurable (clip c) :=
  (measurable_const.max (measurable_id.min measurable_const))

/-! ### `Lᵖ` bound by duality -/

/-- If `∫ Gψ ≤ M ‖ψ‖_{q}` for all bounded measurable `ψ` (`q = p/(p-1)`), then `‖G‖_p ≤ M`. -/
theorem lintegral_rpow_le_of_dual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p) {G : α → ℝ} (hG : Integrable G μ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ ψ : α → ℝ, Measurable ψ → (∃ C, 0 ≤ C ∧ ∀ x, |ψ x| ≤ C) →
      ∫ x, G x * ψ x ∂μ ≤ M * ((∫⁻ x, ‖ψ x‖ₑ ^ (p / (p - 1)) ∂μ) ^ ((p - 1) / p)).toReal) :
    ∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal M ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set G' := hG.aestronglyMeasurable.mk G
  have hG'm : Measurable G' := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGG' : G =ᵐ[μ] G' := hG.aestronglyMeasurable.ae_eq_mk
  have hG'i : Integrable G' μ := hG.congr hGG'
  -- truncated quantities
  set mL : ℕ → α → ℝ := fun L x => min |G' x| L with hmL
  have hm0 : ∀ L x, 0 ≤ mL L x := fun L x => le_min (abs_nonneg _) (Nat.cast_nonneg _)
  have hmL_le : ∀ L x, mL L x ≤ L := fun L x => min_le_right _ _
  have hmG : ∀ L x, mL L x ≤ |G' x| := fun L x => min_le_left _ _
  have hmm : ∀ L, Measurable (mL L) := fun L => (hG'm.abs).min measurable_const
  have hbound : ∀ L : ℕ, ∫⁻ x, ENNReal.ofReal (mL L x) ^ p ∂μ ≤ ENNReal.ofReal M ^ p := by
    intro L
    set sg : α → ℝ := fun x => if 0 ≤ G' x then 1 else -1 with hsg
    have hsgm : Measurable sg :=
      Measurable.ite (measurableSet_le measurable_const hG'm) measurable_const measurable_const
    have hsg1 : ∀ x, |sg x| ≤ 1 := fun x => by
      simp only [hsg]; split_ifs <;> simp
    have hsgG : ∀ x, G' x * sg x = |G' x| := fun x => by
      simp only [hsg]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    set ψ : α → ℝ := fun x => sg x * mL L x ^ (p - 1) with hψ
    have hψm : Measurable ψ := hsgm.mul ((hmm L).pow_const _)
    have hψb : ∀ x, |ψ x| ≤ (L : ℝ) ^ (p - 1) := fun x => by
      rw [hψ, abs_mul]
      have h1 : |sg x| ≤ 1 := hsg1 x
      have h2 : |mL L x ^ (p - 1)| ≤ (L : ℝ) ^ (p - 1) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (hm0 L x) _)]
        exact Real.rpow_le_rpow (hm0 L x) (hmL_le L x) hp1.le
      calc |sg x| * |mL L x ^ (p - 1)| ≤ 1 * (L : ℝ) ^ (p - 1) :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hI := h ψ hψm ⟨_, by positivity, hψb⟩
    -- `∫ Gψ ≥ ∫ mᵖ`
    set I := (∫⁻ x, ENNReal.ofReal (mL L x) ^ p ∂μ) with hIdef
    have hIle : I ≤ ∫⁻ _, ENNReal.ofReal (L : ℝ) ^ p ∂μ :=
      lintegral_mono fun x => by gcongr; exact hmL_le L x
    have hIfin : I < ⊤ := by
      refine hIle.trans_lt ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
    have hpow : ∀ x, ENNReal.ofReal (mL L x) ^ p = ENNReal.ofReal (mL L x ^ p) := fun x =>
      ENNReal.ofReal_rpow_of_nonneg (hm0 L x) hp0.le
    have hIreal : I.toReal = ∫ x, mL L x ^ p ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
        Real.rpow_nonneg (hm0 L x) _) ((hmm L).pow_const _).aestronglyMeasurable]
      simp_rw [hIdef, hpow]
    have hlow : I.toReal ≤ ∫ x, G x * ψ x ∂μ := by
      rw [hIreal, integral_congr_ae (hGG'.mono fun x hx => by simp only [hx] :
        (fun x => G x * ψ x) =ᵐ[μ] fun x => G' x * ψ x)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hm0 L x) _)
        ?_ (Eventually.of_forall fun x => ?_)
      · refine (hG'i.norm.mul_const ((L : ℝ) ^ (p - 1))).mono' (hG'm.mul hψm).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hψb x) (abs_nonneg _)
      · simp only [hψ]
        have hGs : G' x * (sg x * mL L x ^ (p - 1)) = |G' x| * mL L x ^ (p - 1) := by
          rw [← mul_assoc, hsgG]
        rw [hGs]
        calc mL L x ^ p = mL L x * mL L x ^ (p - 1) := by
              rcases (hm0 L x).eq_or_lt with h0 | h0
              · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne', mul_zero]
              · rw [← Real.rpow_one_add' h0.le (by linarith), add_sub_cancel]
          _ ≤ |G' x| * mL L x ^ (p - 1) := by
              gcongr; exact hmG L x
    -- `‖ψ‖_q^q = I`
    have hψq : ∫⁻ x, ‖ψ x‖ₑ ^ (p / (p - 1)) ∂μ ≤ I := by
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, hpow]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |ψ x| ≤ mL L x ^ (p - 1) := by
        rw [hψ, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hm0 L x) _)]
        have : |sg x| ≤ 1 := hsg1 x
        calc |sg x| * mL L x ^ (p - 1) ≤ 1 * mL L x ^ (p - 1) := by
              gcongr
          _ = _ := one_mul _
      calc |ψ x| ^ (p / (p - 1)) ≤ (mL L x ^ (p - 1)) ^ (p / (p - 1)) :=
            Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
        _ = mL L x ^ p := by
            rw [← Real.rpow_mul (hm0 L x)]; congr 1; field_simp
    -- conclusion: `t ≤ M t^{1/q}` with `t = I`
    have key : I.toReal ≤ M * (I.toReal) ^ ((p - 1) / p) := by
      refine hlow.trans (hI.trans ?_)
      gcongr
      rw [← ENNReal.toReal_rpow]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hIfin.ne hψq)
        (by positivity)
    have ht0 : 0 ≤ I.toReal := ENNReal.toReal_nonneg
    have hIM : I.toReal ≤ M ^ p := by
      rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · have h1 : I.toReal ^ (1 / p) ≤ M := by
          have e : I.toReal = I.toReal ^ (1 / p) * I.toReal ^ ((p - 1) / p) := by
            rw [← Real.rpow_add h0, show 1 / p + (p - 1) / p = 1 by field_simp; ring,
              Real.rpow_one]
          have hpos : 0 < I.toReal ^ ((p - 1) / p) := Real.rpow_pos_of_pos h0 _
          have key' : I.toReal ^ (1 / p) * I.toReal ^ ((p - 1) / p) ≤
              M * I.toReal ^ ((p - 1) / p) := e ▸ key
          exact le_of_mul_le_mul_right key' hpos
        calc I.toReal = (I.toReal ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul ht0, show 1 / p * p = 1 by field_simp, Real.rpow_one]
          _ ≤ M ^ p := Real.rpow_le_rpow (Real.rpow_nonneg ht0 _) h1 hp0.le
    calc I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIfin.ne).symm
      _ ≤ ENNReal.ofReal (M ^ p) := ENNReal.ofReal_le_ofReal hIM
      _ = ENNReal.ofReal M ^ p := (ENNReal.ofReal_rpow_of_nonneg hM hp0.le).symm
  -- monotone convergence in the truncation level
  have hlim : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ = ⨆ L : ℕ, ∫⁻ x, ENNReal.ofReal (mL L x) ^ p ∂μ := by
    rw [lintegral_congr_ae (hGG'.mono fun x hx => by simp only [hx] :
      (fun x => ‖G x‖ₑ ^ p) =ᵐ[μ] fun x => ‖G' x‖ₑ ^ p)]
    rw [← lintegral_iSup (fun L => ((hmm L).ennreal_ofReal.pow_const _))]
    · refine lintegral_congr fun x => ?_
      have hmono : Monotone fun L : ℕ => ENNReal.ofReal (mL L x) := fun a b hab =>
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hab))
      have hsup : ⨆ L : ℕ, ENNReal.ofReal (mL L x) = ‖G' x‖ₑ := by
        refine le_antisymm (iSup_le fun L => ?_) ?_
        · rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hmG L x)
        · obtain ⟨L, hL⟩ := exists_nat_ge |G' x|
          refine le_trans ?_ (le_iSup _ L)
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (le_min le_rfl hL)
      rw [← hsup]
      exact Monotone.map_iSup_of_continuousAt
        (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.monotone_rpow_of_nonneg hp0.le)
        (ENNReal.zero_rpow_of_pos hp0)
    · intro a b hab x
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_min le_rfl
        (by exact_mod_cast hab))) hp0.le
  rw [hlim]
  exact iSup_le hbound

/-! ### Weak limits in `Lᵖ(O)`, `1 < p < ∞` -/

/-- **Weak sequential compactness in `Lᵖ(O)`**, `1 < p < ∞`, `|O| < ∞`, for a countable family
of sequences bounded by `M` in `Lᵖ`: a common subsequence converges weakly (against bounded
functions) to limits `Gⱼ` with `‖Gⱼ‖_p ≤ M`. -/
theorem exists_weak_limit_Lp {O : Set (Sp N)} (hOf : volume O ≠ ⊤) {p : ℝ} (hp : 1 < p)
    (g : ℕ → ℕ → Sp N → ℝ) (hgm : ∀ j n, AEStronglyMeasurable (g j n) (volume.restrict O))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ j n, ∫⁻ x in O, ‖g j n x‖ₑ ^ p ≤ ENNReal.ofReal M ^ p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℕ → Sp N → ℝ,
      (∀ j, Integrable (G j) (volume.restrict O)) ∧
      (∀ j, ∫⁻ x in O, ‖G j x‖ₑ ^ p ≤ ENNReal.ofReal M ^ p) ∧
      ∀ j (ψ : Sp N → ℝ), AEStronglyMeasurable ψ (volume.restrict O) →
        (∃ C, 0 ≤ C ∧ ∀ x, |ψ x| ≤ C) →
        Tendsto (fun n => ∫ x in O, g j (φ n) x * ψ x) atTop (𝓝 (∫ x in O, G j x * ψ x)) := by
  set μ := volume.restrict O with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOf
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  -- integrability of the `g`
  have hgLp : ∀ j n, MemLp (g j n) (ENNReal.ofReal p) μ := fun j n => by
    refine ⟨hgm j n, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ((hb j n).trans_lt (by finiteness)).ne
  have hgi : ∀ j n, Integrable (g j n) μ := fun j n =>
    ((hgLp j n).mono_exponent (by simpa using hp.le)).integrable le_rfl
  have hgfin : ∀ j n, ∫⁻ x, ‖g j n x‖ₑ ∂μ < ⊤ := fun j n => (hgi j n).2
  -- truncation levels `2ⁱ` and the tail estimate
  set r : ℝ := (2 : ℝ) ^ (1 - p) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set lev : ℕ → ℝ := fun i => (2 : ℝ) ^ i with hlev
  have hlev0 : ∀ i, 0 < lev i := fun i => by positivity
  have hlevr : ∀ i : ℕ, lev i ^ (1 - p) = r ^ i := fun i => by
    simp only [hlev, hr]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  set tail : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (r ^ i) * ENNReal.ofReal M ^ p with htail
  have htailr : ∀ j n i, ∫⁻ x in O, ‖g j n x - clip (lev i) (g j n x)‖ₑ ≤ tail i := by
    intro j n i
    calc ∫⁻ x in O, ‖g j n x - clip (lev i) (g j n x)‖ₑ
        ≤ ∫⁻ x in O, ENNReal.ofReal (r ^ i) * ‖g j n x‖ₑ ^ p := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ENNReal.ofReal_mul (by positivity),
            ← hlevr]
          exact ENNReal.ofReal_le_ofReal (abs_sub_clip_le (hlev0 i) hp.le _)
      _ ≤ tail i := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hb j n) _
  have htailfin : ∀ i, tail i < ⊤ := fun i => by simp only [htail]; finiteness
  -- the truncated family and its weak `L²` limits
  set h : ℕ → ℕ → Sp N → ℝ := fun a n x =>
    clip (lev (Nat.unpair a).2) (g (Nat.unpair a).1 n x) with hh
  have hhm : ∀ a n, AEStronglyMeasurable (h a n) μ := fun a n =>
    ((measurable_clip _).comp_aemeasurable (hgm _ n).aemeasurable).aestronglyMeasurable
  have hhb : ∀ a n x, |h a n x| ≤ lev (Nat.unpair a).2 := fun a n x =>
    abs_clip_le (hlev0 _).le _
  have hh2 : ∀ a n, MemLp (h a n) 2 μ := fun a n =>
    MemLp.of_bound (hhm a n) _ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hhb a n x)
  set R : ℕ → ℝ := fun a =>
    (μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (lev (Nat.unpair a).2)).toReal with hR
  have hRb : ∀ a n, eLpNorm (h a n) 2 μ ≤ ENNReal.ofReal (R a) := fun a n => by
    simp only [hR]
    rw [ENNReal.ofReal_toReal (by finiteness)]
    exact eLpNorm_le_of_ae_bound (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hhb a n x)
  obtain ⟨φ, hφ, Y, hY2, hYlim⟩ := exists_weak_limit_L2 h hh2 R hRb
  have hYi : ∀ a, Integrable (Y a) μ := fun a =>
    ((hY2 a).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hYfin : ∀ a, ∫⁻ x, ‖Y a x‖ₑ ∂μ < ⊤ := fun a => (hYi a).2
  -- bounded test functions are in `L²`
  have hψ2 : ∀ ψ : Sp N → ℝ, AEStronglyMeasurable ψ μ → (∃ C, 0 ≤ C ∧ ∀ x, |ψ x| ≤ C) →
      MemLp ψ 2 μ := fun ψ hψ ⟨C, _, hC⟩ =>
    MemLp.of_bound hψ C (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hhgi : ∀ a n, Integrable (h a n) μ := fun a n =>
    ((hh2 a n).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  -- the `L¹`-Cauchy property in the truncation level
  have hcau : ∀ j k l, ∫⁻ x, ‖Y (Nat.pair j k) x - Y (Nat.pair j l) x‖ₑ ∂μ ≤ tail k + tail l := by
    intro j k l
    set D : Sp N → ℝ := fun x => Y (Nat.pair j k) x - Y (Nat.pair j l) x with hD
    have hDi : Integrable D μ := (hYi _).sub (hYi _)
    set D' := hDi.aestronglyMeasurable.mk D
    have hD'm : Measurable D' := hDi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hDD' : D =ᵐ[μ] D' := hDi.aestronglyMeasurable.ae_eq_mk
    set ψ : Sp N → ℝ := fun x => if 0 ≤ D' x then 1 else -1 with hψ
    have hψm : Measurable ψ :=
      Measurable.ite (measurableSet_le measurable_const hD'm) measurable_const measurable_const
    have hψb : ∀ x, |ψ x| ≤ 1 := fun x => by simp only [hψ]; split_ifs <;> simp
    have hψ2' := hψ2 ψ hψm.aestronglyMeasurable ⟨1, zero_le_one, hψb⟩
    -- `∫ D ψ = ∫ |D|`
    have hDψ : ∫ x, D x * ψ x ∂μ = ∫ x, ‖D x‖ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hDD'] with x hx
      simp only [hψ, ← hx, Real.norm_eq_abs]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h0)]
    -- `∫ D ψ = lim ∫ (hₖ - hₗ) ψ`
    have hlim : Tendsto (fun n => ∫ x, (h (Nat.pair j k) (φ n) x - h (Nat.pair j l) (φ n) x) * ψ x ∂μ)
        atTop (𝓝 (∫ x, D x * ψ x ∂μ)) := by
      have h1 := (hYlim (Nat.pair j k) ψ hψ2').sub (hYlim (Nat.pair j l) ψ hψ2')
      have hmulb : ∀ u : Sp N → ℝ, Integrable u μ → Integrable (fun x => u x * ψ x) μ :=
        fun u hu => hu.norm.mono' (hu.1.mul hψm.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs (ψ x)]
            exact mul_le_of_le_one_right (norm_nonneg _) (hψb x))
      have e : ∀ (u v : Sp N → ℝ), Integrable u μ → Integrable v μ →
          ∫ x, (u x - v x) * ψ x ∂μ = ∫ x, u x * ψ x ∂μ - ∫ x, v x * ψ x ∂μ := by
        intro u v hu hv
        simp_rw [sub_mul]
        exact integral_sub (hmulb u hu) (hmulb v hv)
      simp_rw [e _ _ (hhgi _ _) (hhgi _ _)]
      rw [show ∫ x, D x * ψ x ∂μ = (∫ x in O, Y (Nat.pair j k) x * ψ x) -
          ∫ x in O, Y (Nat.pair j l) x * ψ x from e _ _ (hYi _) (hYi _)]
      exact h1
    have hbd : ∀ n, |∫ x, (h (Nat.pair j k) (φ n) x - h (Nat.pair j l) (φ n) x) * ψ x ∂μ| ≤
        (tail k + tail l).toReal := fun n => by
      have hfin : ∫⁻ x, ‖h (Nat.pair j k) (φ n) x - h (Nat.pair j l) (φ n) x‖ₑ ∂μ ≤
          tail k + tail l := by
        calc ∫⁻ x, ‖h (Nat.pair j k) (φ n) x - h (Nat.pair j l) (φ n) x‖ₑ ∂μ
            ≤ ∫⁻ x, (‖g j (φ n) x - h (Nat.pair j k) (φ n) x‖ₑ +
                ‖g j (φ n) x - h (Nat.pair j l) (φ n) x‖ₑ) ∂μ := by
              refine lintegral_mono fun x => ?_
              calc ‖h (Nat.pair j k) (φ n) x - h (Nat.pair j l) (φ n) x‖ₑ
                  = ‖(g j (φ n) x - h (Nat.pair j l) (φ n) x) -
                      (g j (φ n) x - h (Nat.pair j k) (φ n) x)‖ₑ := by congr 1; ring
                _ ≤ _ := by rw [add_comm]; exact enorm_sub_le
          _ ≤ ∫⁻ x, ‖g j (φ n) x - h (Nat.pair j k) (φ n) x‖ₑ ∂μ +
                ∫⁻ x, ‖g j (φ n) x - h (Nat.pair j l) (φ n) x‖ₑ ∂μ :=
              le_of_eq (lintegral_add_left' ((hgm j (φ n)).sub (hhm _ _)).enorm _)
          _ ≤ tail k + tail l := by
              gcongr
              · simpa [hh, Nat.unpair_pair] using htailr j (φ n) k
              · simpa [hh, Nat.unpair_pair] using htailr j (φ n) l
      have := abs_integral_mul_le (μ := μ) zero_le_one hψb
        (hfin.trans_lt (ENNReal.add_lt_top.2 ⟨htailfin k, htailfin l⟩))
      rw [one_mul] at this
      exact this.trans (ENNReal.toReal_mono (by finiteness) hfin)
    have hle : ∫ x, ‖D x‖ ∂μ ≤ (tail k + tail l).toReal := by
      rw [← hDψ]
      exact (le_abs_self _).trans (le_of_tendsto' hlim.abs hbd)
    rw [← ofReal_integral_norm_eq_lintegral_enorm hDi]
    calc ENNReal.ofReal (∫ x, ‖D x‖ ∂μ) ≤ ENNReal.ofReal (tail k + tail l).toReal :=
          ENNReal.ofReal_le_ofReal hle
      _ = tail k + tail l := ENNReal.ofReal_toReal (by finiteness)
  -- the `L¹` limits
  have htail' : ∀ i, tail i = ENNReal.ofReal (r ^ i * M ^ p) := fun i => by
    simp only [htail]
    rw [ENNReal.ofReal_rpow_of_nonneg hM hp0.le, ← ENNReal.ofReal_mul (by positivity)]
  set B : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (4 * (M ^ p + 1) * r ^ i) with hB
  have hBsum : ∑' i, B i ≠ ⊤ := by
    simp only [hB]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hYcau : ∀ j K k l, K ≤ k → K ≤ l →
      eLpNorm (Y (Nat.pair j k) - Y (Nat.pair j l)) 1 μ < B K := by
    intro j K k l hk hl
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine (hcau j k l).trans_lt ?_
    have hMp : 0 ≤ M ^ p := by positivity
    have hrk : r ^ k ≤ r ^ K := pow_le_pow_of_le_one hr0.le hr1.le hk
    have hrl : r ^ l ≤ r ^ K := pow_le_pow_of_le_one hr0.le hr1.le hl
    rw [htail', htail', ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hrK : 0 < r ^ K := pow_pos hr0 K
    nlinarith
  have hG := fun j => Lp.cauchy_complete_eLpNorm (μ := μ) (p := 1) le_rfl
    (fun i => (hY2 (Nat.pair j i)).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hBsum (hYcau j)
  choose G hG1 hGlim using hG
  have hGi : ∀ j, Integrable (G j) μ := fun j => memLp_one_iff_integrable.1 (hG1 j)
  -- integrability of products with bounded functions
  have hmulC : ∀ (u ψ : Sp N → ℝ) (C : ℝ), Integrable u μ → AEStronglyMeasurable ψ μ →
      (∀ x, |ψ x| ≤ C) → Integrable (fun x => u x * ψ x) μ := fun u ψ C hu hψ hC =>
    (hu.norm.mul_const C).mono' (hu.1.mul hψ) (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (ψ x)]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
  -- weak convergence against bounded functions
  have hconv : ∀ j (ψ : Sp N → ℝ), AEStronglyMeasurable ψ μ → (∃ C, 0 ≤ C ∧ ∀ x, |ψ x| ≤ C) →
      Tendsto (fun n => ∫ x in O, g j (φ n) x * ψ x) atTop (𝓝 (∫ x in O, G j x * ψ x)) := by
    intro j ψ hψ ⟨C, hC0, hC⟩
    have h2 := hψ2 ψ hψ ⟨C, hC0, hC⟩
    have ha : Tendsto (fun i => C * (tail i).toReal +
        C * (eLpNorm (Y (Nat.pair j i) - G j) 1 μ).toReal) atTop (𝓝 (C * 0 + C * 0)) := by
      refine (tendsto_const_nhds.mul ?_).add (tendsto_const_nhds.mul ?_)
      · have : Tendsto (fun i => r ^ i * M ^ p) atTop (𝓝 (0 * M ^ p)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const _
        rw [zero_mul] at this
        refine (this.congr fun i => ?_)
        rw [htail', ENNReal.toReal_ofReal (by positivity)]
      · have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hGlim j)
        simpa [Function.comp_def] using this
    simp only [mul_zero, add_zero] at ha
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨i, hi⟩ := (ha.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨Nn, hNn⟩ := Metric.tendsto_atTop.1 (hYlim (Nat.pair j i) ψ h2) (ε / 2) (half_pos hε)
    refine ⟨Nn, fun n hn => ?_⟩
    have hn' := hNn n hn
    rw [Real.dist_eq] at hn' ⊢
    set a := Nat.pair j i
    have e1 : (∫ x in O, g j (φ n) x * ψ x) - ∫ x in O, G j x * ψ x =
        (∫ x in O, (g j (φ n) x - h a (φ n) x) * ψ x) +
          ((∫ x in O, h a (φ n) x * ψ x) - ∫ x in O, Y a x * ψ x) +
          ∫ x in O, (Y a x - G j x) * ψ x := by
      simp_rw [sub_mul]
      rw [integral_sub (hmulC _ _ C (hgi j _) hψ hC) (hmulC _ _ C (hhgi a _) hψ hC),
        integral_sub (hmulC _ _ C (hYi a) hψ hC) (hmulC _ _ C (hGi j) hψ hC)]
      ring
    have b1 : |∫ x in O, (g j (φ n) x - h a (φ n) x) * ψ x| ≤ C * (tail i).toReal := by
      have hf : ∫⁻ x, ‖g j (φ n) x - h a (φ n) x‖ₑ ∂μ ≤ tail i := by
        simpa [a, hh, Nat.unpair_pair] using htailr j (φ n) i
      exact (abs_integral_mul_le hC0 hC (hf.trans_lt (htailfin i))).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (htailfin i).ne hf) hC0)
    have b3 : |∫ x in O, (Y a x - G j x) * ψ x| ≤
        C * (eLpNorm (Y a - G j) 1 μ).toReal := by
      have hfin : ∫⁻ x, ‖Y a x - G j x‖ₑ ∂μ < ⊤ := ((hYi a).sub (hGi j)).2
      refine (abs_integral_mul_le hC0 hC hfin).trans (le_of_eq ?_)
      rw [eLpNorm_one_eq_lintegral_enorm]; rfl
    rw [e1]
    calc |(∫ x in O, (g j (φ n) x - h a (φ n) x) * ψ x) +
          ((∫ x in O, h a (φ n) x * ψ x) - ∫ x in O, Y a x * ψ x) +
          ∫ x in O, (Y a x - G j x) * ψ x|
        ≤ |∫ x in O, (g j (φ n) x - h a (φ n) x) * ψ x| +
          |(∫ x in O, h a (φ n) x * ψ x) - ∫ x in O, Y a x * ψ x| +
          |∫ x in O, (Y a x - G j x) * ψ x| := abs_add_three _ _ _
      _ < ε := by linarith
  -- the bound on `‖Gⱼ‖_p`
  have hGb : ∀ j, ∫⁻ x in O, ‖G j x‖ₑ ^ p ≤ ENNReal.ofReal M ^ p := by
    intro j
    refine lintegral_rpow_le_of_dual hp (hGi j) hM fun ψ hψm ⟨C, hC0, hC⟩ => ?_
    refine le_of_tendsto' (hconv j ψ hψm.aestronglyMeasurable ⟨C, hC0, hC⟩) fun n => ?_
    have hψle : ∫⁻ x, ‖ψ x‖ₑ ^ (p / (p - 1)) ∂μ ≤ ∫⁻ _, ENNReal.ofReal C ^ (p / (p - 1)) ∂μ :=
      lintegral_mono fun x => by
        gcongr
        rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hC x)
    have hψfin : ∫⁻ x, ‖ψ x‖ₑ ^ (p / (p - 1)) ∂μ < ⊤ := by
      refine hψle.trans_lt ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
    have hHol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (hgm j (φ n)).aemeasurable.enorm hψm.aemeasurable.enorm
    have hgp : (∫⁻ x, ‖g j (φ n) x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal M := by
      calc (∫⁻ x, ‖g j (φ n) x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (ENNReal.ofReal M ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (hb j (φ n)) (by positivity)
        _ = ENNReal.ofReal M := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hq' : 1 / (p / (p - 1)) = (p - 1) / p := one_div_div _ _
    rw [hq'] at hHol
    set X := (∫⁻ x, ‖ψ x‖ₑ ^ (p / (p - 1)) ∂μ) ^ ((p - 1) / p)
    have hXfin : X ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
      have : 0 < p - 1 := by linarith
      positivity) hψfin.ne
    calc ∫ x in O, g j (φ n) x * ψ x ≤ |∫ x in O, g j (φ n) x * ψ x| := le_abs_self _
      _ ≤ (∫⁻ x, ENNReal.ofReal ‖g j (φ n) x * ψ x‖ ∂μ).toReal := by
          have := norm_integral_le_lintegral_norm (μ := μ) (fun x => g j (φ n) x * ψ x)
          rwa [Real.norm_eq_abs] at this
      _ ≤ (ENNReal.ofReal M * X).toReal := by
          refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin) ?_
          calc ∫⁻ x, ENNReal.ofReal ‖g j (φ n) x * ψ x‖ ∂μ
              = ∫⁻ x, ((fun x => ‖g j (φ n) x‖ₑ) * fun x => ‖ψ x‖ₑ) x ∂μ := by
                refine lintegral_congr fun x => ?_
                simp only [Pi.mul_apply]
                rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
            _ ≤ _ := hHol
            _ ≤ ENNReal.ofReal M * X := by gcongr
      _ = M * X.toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  exact ⟨φ, hφ, G, hGi, hGb, hconv⟩

/-! ### `Lᵖ` limits of bounded sequences of `W^{1,p}` are in `W^{1,p}` (`p > 1`) -/

variable {m : ℕ}

/-- The coefficient `(A e_j)_i` of a matrix. -/
def mcoeff (A : Mat m N) (i : Fin m) (j : Fin N) : ℝ := A (Pi.single j 1) i

theorem abs_mcoeff_le (A : Mat m N) (i : Fin m) (j : Fin N) : |mcoeff A i j| ≤ ‖A‖ := by
  have h1 : |mcoeff A i j| ≤ ‖A (Pi.single j 1)‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (A (Pi.single j 1)) i
  refine h1.trans ((A.le_opNorm _).trans ?_)
  have : ‖(Pi.single j (1 : ℝ) : Sp N)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_apply, hk]
  calc ‖A‖ * ‖(Pi.single j (1 : ℝ) : Sp N)‖ ≤ ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := mul_one _

theorem continuous_mcoeff (i : Fin m) (j : Fin N) : Continuous fun A : Mat m N => mcoeff A i j :=
  (continuous_apply i).comp ((ContinuousLinearMap.apply ℝ (Tgt m) (Pi.single j 1)).continuous)

theorem apply_eq_sum_mcoeff (A : Mat m N) (w : Sp N) (i : Fin m) :
    A w i = ∑ j, mcoeff A i j * w j := by
  have hw : w = ∑ j, w j • (Pi.single j (1 : ℝ) : Sp N) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, Finset.sum_apply, mcoeff, mul_comm]

/-- The matrix with coefficients `c i j`. -/
noncomputable def matOf (c : Fin m → Fin N → ℝ) : Mat m N :=
  ∑ i, ∑ j, c i j • (ContinuousLinearMap.proj j : Sp N →L[ℝ] ℝ).smulRight
    (Pi.single i (1 : ℝ) : Tgt m)

theorem matOf_apply (c : Fin m → Fin N → ℝ) (w : Sp N) (i : Fin m) :
    matOf c w i = ∑ j, c i j * w j := by
  simp [matOf, ContinuousLinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]

theorem norm_matOf_le (c : Fin m → Fin N → ℝ) : ‖matOf c‖ ≤ ∑ i, ∑ j, |c i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [matOf_apply, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |c i j * w j| ≤ ∑ j, |c i j| * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w j) (abs_nonneg _)
    _ ≤ ∑ i', ∑ j, |c i' j| * ‖w‖ := Finset.single_le_sum (f := fun i' => ∑ j, |c i' j| * ‖w‖)
        (fun i' _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)
    _ = ∑ i, (∑ j, |c i j|) * ‖w‖ := by simp [Finset.sum_mul]

theorem continuous_matOf : Continuous (matOf (m := m) (N := N)) := by
  unfold matOf
  fun_prop

theorem memLp_matOf {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (c : Fin m → Fin N → α → ℝ) (hc : ∀ i j, MemLp (c i j) p μ) :
    MemLp (fun x => matOf fun i j => c i j x) p μ := by
  have hm : AEStronglyMeasurable (fun x => matOf fun i j => c i j x) μ := by
    unfold matOf
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hc i j).1.smul_const _
  have hs : MemLp (fun x => ∑ i, ∑ j, |c i j x|) p μ :=
    memLp_finset_sum _ fun i _ => memLp_finset_sum _ fun j _ => (hc i j).abs
  refine hs.of_le hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_matOf_le _

/-- **The `Lᵖ` limit of a sequence bounded in `W^{1,p}(O)`, `1 < p < ∞`, is in `W^{1,p}(O)`.** -/
theorem exists_W1p_of_tendsto {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (u : ℕ → W1p N m (ENNReal.ofReal p) O) (v : Sp N → Tgt m)
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict O))
    (hconv : Tendsto (fun n => eLpNorm ((u n).toFun - v) (ENNReal.ofReal p) (volume.restrict O))
      atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n, eLpNorm (u n).grad (ENNReal.ofReal p) (volume.restrict O) ≤ ENNReal.ofReal M) :
    ∃ w : W1p N m (ENNReal.ofReal p) O, w.toFun = v := by
  classical
  set μ := volume.restrict O with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOb.measure_lt_top.ne
  have hp0 : 0 < p := by linarith
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  -- the coefficient sequences
  set gfam : ℕ → ℕ → Sp N → ℝ := fun c n x =>
    if h : (Nat.unpair c).1 < m ∧ (Nat.unpair c).2 < N then
      mcoeff ((u n).grad x) ⟨_, h.1⟩ ⟨_, h.2⟩ else 0 with hgfam
  have hgm : ∀ c n, AEStronglyMeasurable (gfam c n) μ := fun c n => by
    simp only [hgfam]
    split_ifs with h
    · exact (continuous_mcoeff _ _).comp_aestronglyMeasurable (u n).memLp_grad.1
    · exact aestronglyMeasurable_const
  have hgb : ∀ c n, ∫⁻ x in O, ‖gfam c n x‖ₑ ^ p ≤ ENNReal.ofReal M ^ p := fun c n => by
    calc ∫⁻ x in O, ‖gfam c n x‖ₑ ^ p ≤ ∫⁻ x in O, ‖(u n).grad x‖ₑ ^ p := by
          refine lintegral_mono fun x => ?_
          gcongr
          simp only [hgfam]
          split_ifs with h
          · rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (abs_mcoeff_le _ _ _)
          · simp
      _ = eLpNorm (u n).grad (ENNReal.ofReal p) μ ^ p := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
            hpt, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal M ^ p := ENNReal.rpow_le_rpow (hb n) hp0.le
  obtain ⟨φ, hφ, Gc, hGi, hGb, hGw⟩ := exists_weak_limit_Lp hOb.measure_lt_top.ne hp gfam hgm hM hgb
  have hgLp' : ∀ c n, Integrable (gfam c n) μ := fun c n => by
    refine (MemLp.integrable (q := ENNReal.ofReal p) ?_ ⟨hgm c n, ?_⟩)
    · simpa using (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
    · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top, hpt]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((hgb c n).trans_lt (by finiteness)).ne
  -- the limit gradient
  set G : Sp N → Mat m N := fun x => matOf fun i j => Gc (Nat.pair i j) x with hG
  have hGc : ∀ c, MemLp (Gc c) (ENNReal.ofReal p) μ := fun c => by
    refine ⟨(hGi c).1, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top, hpt]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ((hGb c).trans_lt (by finiteness)).ne
  have hGLp : MemLp G (ENNReal.ofReal p) μ :=
    memLp_matOf (fun i j => Gc (Nat.pair i j)) fun i j => hGc _
  -- convergence of the left-hand sides
  have hfun : ∀ (f : Sp N → ℝ), Continuous f → HasCompactSupport f → tsupport f ⊆ O →
      Tendsto (fun n => ∫ y, f y • (u (φ n)).toFun y) atTop (𝓝 (∫ y, f y • v y)) := by
    intro f hf hcs hsub
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hcs
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hzero : ∀ (F : Sp N → Tgt m) (y : Sp N), y ∉ O → f y • F y = 0 := fun F y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h)), zero_smul]
    have hint : ∀ F : Sp N → Tgt m, MemLp F (ENNReal.ofReal p) μ →
        Integrable (fun y => f y • F y) μ := fun F hF =>
      ((hF.integrable (by simpa using (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p))).norm.const_mul
        C).mono' (hf.aestronglyMeasurable.smul hF.1) (Eventually.of_forall fun y => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
    have hL1 : Tendsto (fun n => eLpNorm ((u (φ n)).toFun - v) 1 μ) atTop (𝓝 0) := by
      have h1 : ∀ n, eLpNorm ((u (φ n)).toFun - v) 1 μ ≤
          eLpNorm ((u (φ n)).toFun - v) (ENNReal.ofReal p) μ *
            μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) := fun n =>
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by simpa using hp.le)
          ((u (φ n)).memLp.1.sub hv.1)
      have h2 : Tendsto (fun n => eLpNorm ((u (φ n)).toFun - v) (ENNReal.ofReal p) μ *
          μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)) atTop (𝓝 0) := by
        have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal := by
          rw [hpt]; simp only [ENNReal.toReal_one, div_one]
          have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp.le
          linarith
        have := ENNReal.Tendsto.mul_const (hconv.comp hφ.tendsto_atTop)
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ univ)))
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) h1
    have hset : ∀ F : Sp N → Tgt m, ∫ y, f y • F y = ∫ y in O, f y • F y := fun F =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero F)).symm
    simp_rw [hset]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hT : Tendsto (fun n => C * (eLpNorm ((u (φ n)).toFun - v) 1 μ).toReal) atTop
        (𝓝 (C * 0)) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
      exact tendsto_const_nhds.mul (by simpa [Function.comp_def] using this)
    rw [mul_zero] at hT
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hT
    rw [← integral_sub (hint _ (u (φ n)).memLp) (hint _ hv)]
    have hd : Integrable (fun y => (u (φ n)).toFun y - v y) μ :=
      ((u (φ n)).memLp.sub hv).integrable (by simpa using (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p))
    calc ‖∫ y in O, (f y • (u (φ n)).toFun y - f y • v y)‖
        ≤ ∫ y in O, ‖f y • (u (φ n)).toFun y - f y • v y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in O, C * ‖(u (φ n)).toFun y - v y‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
            (hd.norm.const_mul C) (Eventually.of_forall fun y => ?_)
          show ‖f y • (u (φ n)).toFun y - f y • v y‖ ≤ C * ‖(u (φ n)).toFun y - v y‖
          rw [← smul_sub, norm_smul]
          exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
      _ = C * (eLpNorm ((u (φ n)).toFun - v) 1 μ).toReal := by
          rw [integral_const_mul, eLpNorm_one_eq_lintegral_enorm,
            integral_norm_eq_lintegral_enorm hd.1]
          rfl
  -- convergence of the right-hand sides
  have hgfam : ∀ (i : Fin m) (j : Fin N) n y, gfam (Nat.pair i j) n y = mcoeff ((u n).grad y) i j :=
    fun i j n y => by
      simp only [hgfam, Nat.unpair_pair]
      rw [dif_pos ⟨i.2, j.2⟩]
  have hgradc : ∀ (f : Sp N → ℝ), Continuous f → HasCompactSupport f → tsupport f ⊆ O →
      ∀ w : Sp N, Tendsto (fun n => ∫ y, f y • (u (φ n)).grad y w) atTop
        (𝓝 (∫ y, f y • G y w)) := by
    intro f hf hcs hsub w
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hcs
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hfb : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := ⟨C, hC0, fun x => by
      rw [← Real.norm_eq_abs]; exact hC x⟩
    have hzero : ∀ (F : Sp N → Mat m N) (y : Sp N), y ∉ O → f y • F y w = 0 := fun F y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h)), zero_smul]
    have hset : ∀ F : Sp N → Mat m N, ∫ y, f y • F y w = ∫ y in O, f y • F y w := fun F =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero F)).symm
    simp_rw [hset]
    have hint : ∀ F : Sp N → Mat m N, MemLp F (ENNReal.ofReal p) μ →
        Integrable (fun y => f y • F y w) μ := fun F hF => by
      have h1 : Integrable F μ :=
        hF.integrable (by simpa using (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p))
      refine ((h1.norm.const_mul C).mul_const ‖w‖).mono'
        (hf.aestronglyMeasurable.smul ((ContinuousLinearMap.apply ℝ (Tgt m) w).continuous.comp_aestronglyMeasurable h1.1))
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hC y) ((F y).le_opNorm w) (norm_nonneg _) hC0
    rw [tendsto_pi_nhds]
    intro i
    have hcomp : ∀ F : Sp N → Mat m N, MemLp F (ENNReal.ofReal p) μ →
        (∫ y in O, f y • F y w) i = ∫ y in O, f y * F y w i := fun F hF => by
      have := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => ℝ) i) (hint F hF)
      simpa using this.symm
    rw [hcomp _ hGLp]
    simp_rw [hcomp _ (u (φ _)).memLp_grad]
    -- expand in coefficients
    have hexp : ∀ n, ∫ y in O, f y * (u (φ n)).grad y w i =
        ∑ j, w j * ∫ y in O, gfam (Nat.pair i j) (φ n) y * f y := fun n => by
      have hint' : ∀ j : Fin N, Integrable (fun y => gfam (Nat.pair i j) (φ n) y * f y) μ := fun j =>
        ((hgLp' (Nat.pair i j) (φ n)).norm.mul_const C).mono'
          ((hgm _ _).mul hf.aestronglyMeasurable) (Eventually.of_forall fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))
      simp_rw [← integral_const_mul]
      rw [← integral_finset_sum _ fun j _ => (hint' j).const_mul (w j)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [apply_eq_sum_mcoeff, Finset.mul_sum, hgfam]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hexpG : ∫ y in O, f y * G y w i = ∑ j, w j * ∫ y in O, Gc (Nat.pair i j) y * f y := by
      have hint' : ∀ j : Fin N, Integrable (fun y => Gc (Nat.pair i j) y * f y) μ := fun j =>
        ((hGi (Nat.pair i j)).norm.mul_const C).mono'
          ((hGi _).1.mul hf.aestronglyMeasurable) (Eventually.of_forall fun y => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))
      simp_rw [← integral_const_mul]
      rw [← integral_finset_sum _ fun j _ => (hint' j).const_mul (w j)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hG, matOf_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp, hexpG]
    exact tendsto_finset_sum _ fun j _ =>
      (hGw (Nat.pair i j) f hf.aestronglyMeasurable hfb).const_mul (w j)
  -- the weak gradient of `v`
  have hweak : HasWeakGrad O v G := by
    intro ψ hψ hcs hsub w
    have hf1c : Continuous fun y => fderiv ℝ ψ y w :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs1 : support (fun y => fderiv ℝ ψ y w) ⊆ tsupport ψ := fun y hy => by
      refine tsupport_fderiv_subset ℝ (subset_tsupport _ ?_)
      intro h; exact hy (by simp only [h, ContinuousLinearMap.zero_apply])
    have hf1s : HasCompactSupport fun y => fderiv ℝ ψ y w := hcs.mono' hs1
    have hf1t : tsupport (fun y => fderiv ℝ ψ y w) ⊆ O :=
      (closure_minimal hs1 (isClosed_tsupport _)).trans hsub
    have hL := hfun _ hf1c hf1s hf1t
    have hR := (hgradc ψ hψ.continuous hcs hsub w).neg
    have heq : ∀ n, ∫ y, fderiv ℝ ψ y w • (u (φ n)).toFun y = -∫ y, ψ y • (u (φ n)).grad y w :=
      fun n => (u (φ n)).weak ψ hψ hcs hsub w
    exact tendsto_nhds_unique hL (hR.congr fun n => (heq n).symm)
  exact ⟨⟨v, G, hv, hGLp, hweak⟩, rfl⟩

end StochHomog
