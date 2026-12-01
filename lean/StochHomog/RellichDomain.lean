import StochHomog.Rellich

/-!
# Rellich–Kondrachov on bounded Lipschitz domains

* charts of a Lipschitz domain `Ω` give charts of the exterior `(cl Ω)ᶜ` (`chart_compl_closure`);
* `exists_extension_domain`: extension `W^{1,p}(O) → W^{1,p}_0(Q_R)` for a bounded open set `O`
  with Lipschitz boundary and `cl O ⊆ Q_R` (charts of the exterior, partition of unity, reflection
  in each chart via `chart_extension`, and a final cut-off);
* `citedRellich`: the Rellich–Kondrachov theorem `CitedRellich` for `1 < p < ∞`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- Moving along the direction `T⁻¹ e₀` shifts the `0`-th chart coordinate and leaves `g`
unchanged. -/
theorem chart_shift [NeZero N] (T : Sp N ≃L[ℝ] Sp N) {g : Sp N → ℝ}
    (hg0 : ∀ z, g z = g (update z 0 0)) (x y : Sp N) (t : ℝ) :
    T (y + t • T.symm (Pi.single 0 1) - x) 0 = T (y - x) 0 + t ∧
      g (T (y + t • T.symm (Pi.single 0 1) - x)) = g (T (y - x)) := by
  have e : T (y + t • T.symm (Pi.single 0 1) - x) = T (y - x) + t • Pi.single 0 1 := by
    rw [show y + t • T.symm (Pi.single 0 1) - x = (y - x) + t • T.symm (Pi.single 0 1) by abel,
      map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [e]
  refine ⟨by simp, ?_⟩
  rw [hg0, hg0 (T (y - x))]
  congr 1
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [update_of_ne hi, Pi.single_apply, hi]

/-- In a chart, the closure of a Lipschitz subgraph is the closed subgraph. -/
theorem mem_closure_iff_chart [NeZero N] {Ω W : Set (Sp N)} (hW : IsOpen W)
    (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) {g : Sp N → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0))
    (hiff : ∀ y ∈ W, (y ∈ Ω ↔ T (y - x) 0 < g (T (y - x)))) {y : Sp N} (hy : y ∈ W) :
    y ∈ closure Ω ↔ T (y - x) 0 ≤ g (T (y - x)) := by
  have hΦc : Continuous fun y : Sp N => T (y - x) :=
    T.continuous.comp (continuous_id.sub continuous_const)
  constructor
  · intro hcl
    by_contra h
    push_neg at h
    set S := W ∩ {y' | g (T (y' - x)) < T (y' - x) 0}
    have hSo : IsOpen S :=
      hW.inter (isOpen_lt (hg.continuous.comp hΦc) ((continuous_apply 0).comp hΦc))
    obtain ⟨z, ⟨hzW, hz⟩, hzΩ⟩ := mem_closure_iff.1 hcl S hSo ⟨hy, h⟩
    exact lt_asymm hz ((hiff z hzW).1 hzΩ)
  · intro h
    set e := T.symm (Pi.single 0 1)
    set c : ℝ → Sp N := fun t => y + (-t) • e
    have hc : Tendsto c (𝓝[>] 0) (𝓝 y) := by
      have : Tendsto c (𝓝 0) (𝓝 (c 0)) :=
        (continuous_const.add (continuous_neg.smul continuous_const)).tendsto 0
      simp only [c, neg_zero, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [hc (hW.mem_nhds hy), self_mem_nhdsWithin] with t htW ht
    rw [mem_preimage] at htW
    obtain ⟨h1, h2⟩ := chart_shift T hg0 x y (-t)
    refine (hiff _ htW).2 ?_
    simp only [c, e] at htW ⊢
    rw [h1, h2]
    have : (0 : ℝ) < t := ht
    linarith

/-- In a chart, a point of the interior of `cl Ω` lies in `Ω`. -/
theorem mem_of_notMem_closure_compl_chart [NeZero N] {Ω W : Set (Sp N)} (hW : IsOpen W)
    (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) {g : Sp N → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0))
    (hiff : ∀ y ∈ W, (y ∈ Ω ↔ T (y - x) 0 < g (T (y - x)))) {y : Sp N} (hy : y ∈ W)
    (h : y ∉ closure (closure Ω)ᶜ) : y ∈ Ω := by
  rw [closure_compl, mem_compl_iff, not_not] at h
  by_contra hyΩ
  have hle : g (T (y - x)) ≤ T (y - x) 0 := by
    by_contra h'; push_neg at h'; exact hyΩ ((hiff y hy).2 h')
  set e := T.symm (Pi.single 0 1)
  set c : ℝ → Sp N := fun t => y + t • e
  have hc : Tendsto c (𝓝[>] 0) (𝓝 y) := by
    have : Tendsto c (𝓝 0) (𝓝 (c 0)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simp only [c, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hc (hW.mem_nhds hy), hc (isOpen_interior.mem_nhds h), self_mem_nhdsWithin]
      with t htW htI ht
    rw [mem_preimage] at htW htI
    obtain ⟨h1, h2⟩ := chart_shift T hg0 x y t
    have hcl := (mem_closure_iff_chart hW T x hg hg0 hiff htW).1 (interior_subset htI)
    simp only [c, e] at hcl
    rw [h1, h2] at hcl
    have : (0 : ℝ) < t := ht
    linarith
  exact hev.exists.elim fun _ h => h

/-- The reflection `z ↦ (-z₀, z₁, …)`. -/
noncomputable def negZero [NeZero N] : Sp N ≃L[ℝ] Sp N :=
  ContinuousLinearEquiv.piCongrRight fun i : Fin N =>
    if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem negZero_apply_zero [NeZero N] (z : Sp N) : negZero z 0 = -z 0 := by
  simp [negZero, ContinuousLinearEquiv.piCongrRight_apply]

theorem update_negZero [NeZero N] (z : Sp N) : update (negZero z) 0 0 = update z 0 0 := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [update_of_ne hi, negZero, ContinuousLinearEquiv.piCongrRight_apply, hi]

/-- **Charts of the exterior.** A chart of `Ω` at `x` gives a chart of `(cl Ω)ᶜ` at `x`, with
`T' = negZero ∘ T` and `g' = -g`. -/
theorem chart_compl_closure [NeZero N] {Ω W : Set (Sp N)} (hW : IsOpen W)
    (T : Sp N ≃L[ℝ] Sp N) (x : Sp N) {g : Sp N → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : ∀ z, g z = g (update z 0 0))
    (hiff : ∀ y ∈ W, (y ∈ Ω ↔ T (y - x) 0 < g (T (y - x)))) :
    LipschitzWith K (fun z => -g z) ∧ (∀ z, -g z = -g (update z 0 0)) ∧
      ∀ y ∈ W, (y ∈ (closure Ω)ᶜ ↔
        (T.trans negZero) (y - x) 0 < -g ((T.trans negZero) (y - x))) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_neg_neg] using hg.dist_le_mul a b, fun z => by rw [← hg0], fun y hy => ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, negZero_apply_zero, hg0 (negZero _), update_negZero,
    ← hg0, mem_compl_iff, mem_closure_iff_chart hW T x hg hg0 hiff hy]
  constructor
  · intro h; linarith [not_le.1 h]
  · intro h; exact not_le.2 (by linarith)

/-- **Extension operator for bounded Lipschitz domains**: `W^{1,p}(O) → W^{1,p}_0(Q_R)` when
`cl O ⊆ Q_R`, with `‖E u‖_{W^{1,p}} ≤ C ‖u‖_{W^{1,p}(O)}`. Charts of the exterior `(cl O)ᶜ`
(`chart_compl_closure`), a partition of unity, the reflection of `chart_extension` in each chart,
and a final cut-off equal to `1` near `cl O`. -/
theorem exists_extension_domain [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hLip : HasLipschitzBoundary O) {R : ℝ} (hOR : closure O ⊆ cube R 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p N m p O, ∃ E : W1p N m p univ,
      (∀ y ∉ cube R 0, E.toFun y = 0) ∧ E.toFun =ᵐ[volume.restrict O] u.toFun ∧
      eLpNorm E.toFun p volume ≤ C * (eLpNorm u.toFun p (volume.restrict O) +
        eLpNorm u.grad p (volume.restrict O)) ∧
      eLpNorm E.grad p volume ≤ C * (eLpNorm u.toFun p (volume.restrict O) +
        eLpNorm u.grad p (volume.restrict O)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set Y : Set (Sp N) := cube R 0
  have hYo : IsOpen Y := isOpen_cube _ _
  have hYb : Bornology.IsBounded Y := isBounded_cube _ _
  have hclc : IsCompact (closure O) := hOb.isCompact_closure
  have hOm := hOo.measurableSet
  have hfrc : IsCompact (frontier O) :=
    hclc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hOH : ∀ y ∈ O, y ∉ (closure O)ᶜ := fun y hy h => h (subset_closure hy)
  -- the charts
  have hch : ∀ x ∈ frontier O, ∃ T : Sp N ≃L[ℝ] Sp N, ∃ g : Sp N → ℝ, ∃ K : ℝ≥0, ∃ r : ℝ,
      0 < r ∧ ball x r ⊆ Y ∧ LipschitzWith K g ∧ (∀ z, g z = g (update z 0 0)) ∧
        ∀ y ∈ ball x r, (y ∈ O ↔ T (y - x) 0 < g (T (y - x))) := by
    intro x hx
    obtain ⟨T, g, K, U, hU, hg, hg0, hiff⟩ := hLip x hx
    have hxY : x ∈ Y := hOR (frontier_subset_closure hx)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hYo.mem_nhds hxY))
    exact ⟨T, g, K, r, hr, fun y hy => (hrU hy).2, hg, hg0, fun y hy => hiff y (hrU hy).1⟩
  choose! T g K r hr hrY hg hg0 hiff using hch
  obtain ⟨t, ht⟩ := hfrc.elim_finite_subcover (fun x : frontier O => ball (x : Sp N) (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  set c : t → Sp N := fun j => ((j : frontier O) : Sp N)
  have hcf : ∀ j, c j ∈ frontier O := fun j => (j : frontier O).2
  set U : Option t → Set (Sp N) := fun i => Option.elim i O (fun j => ball (c j) (r (c j)))
  have hUo : ∀ i, IsOpen (U i) := fun i => by
    cases i with
    | none => exact hOo
    | some j => exact isOpen_ball
  have hUY : ∀ i, U i ⊆ Y := fun i => by
    cases i with
    | none => exact subset_closure.trans hOR
    | some j => exact hrY _ (hcf j)
  have hcov : closure O ⊆ ⋃ i, U i := by
    intro y hy
    rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy | hy
    · exact mem_iUnion.2 ⟨none, hy⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx⟩
  obtain ⟨δ, hδ, hδU⟩ := hclc.exists_cthickening_subset_open (isOpen_iUnion hUo) hcov
  obtain ⟨θ, hθ, hθs, hθ0, hθ1, hθle⟩ := exists_smooth_partition (isClosed_cthickening (δ := δ)
    (E := closure O)) U hUo hδU
  have hθc : ∀ i, HasCompactSupport (θ i) := fun i =>
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hYb.subset ((hθs i).trans (hUY i)))
  have hbd : ∀ i, ∃ a b : ℝ≥0, (∀ y, ‖θ i y‖ ≤ a) ∧ ∀ y, ‖fderiv ℝ (θ i) y‖ ≤ b := fun i =>
    exists_bounds_of_contDiff (hθ i) (hθc i)
  choose a b ha hb using hbd
  -- the second cut-offs
  have hcut : ∀ j : t, ∃ χ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ ball (c j) (r (c j)) ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        ∀ y ∈ tsupport (θ (some j)), χ y = 1 := fun j => by
    obtain ⟨χ, h1, h2, h3, W, -, hKW, hW⟩ := exists_smooth_cutoff (hθc (some j)) isOpen_ball
      (hθs (some j))
    exact ⟨χ, h1, h2, h3, fun y hy => hW y (hKW hy)⟩
  choose χ hχ hχs hχ01 hχ1 using hcut
  have hχc : ∀ j, HasCompactSupport (χ j) := fun j =>
    isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (hYb.subset ((hχs j).trans (hrY _ (hcf j))))
  have hχbd : ∀ j, ∃ a b : ℝ≥0, (∀ y, ‖χ j y‖ ≤ a) ∧ ∀ y, ‖fderiv ℝ (χ j) y‖ ≤ b := fun j =>
    exists_bounds_of_contDiff (hχ j) (hχc j)
  choose a' b' ha' hb' using hχbd
  -- extension in each chart of the exterior
  have hext : ∀ j : t, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p N m p O, ∃ E : W1p N m p univ,
      (∀ᵐ y ∂volume.restrict O, E.toFun y = θ (some j) y • u.toFun y) ∧
      eLpNorm E.toFun p volume ≤ C * eLpNorm u.toFun p (volume.restrict O) ∧
      eLpNorm E.grad p volume ≤ C * (eLpNorm u.toFun p (volume.restrict O) +
        eLpNorm u.grad p (volume.restrict O)) := fun j => by
    obtain ⟨hg', hg0', hiff'⟩ := chart_compl_closure isOpen_ball (T (c j)) (c j)
      (hg _ (hcf j)) (hg0 _ (hcf j)) (hiff _ (hcf j))
    exact chart_extension (m := m) hp hOo hOb isOpen_ball (hYb.subset (hrY _ (hcf j)))
      (fun y hy hn => mem_of_notMem_closure_compl_chart isOpen_ball (T (c j)) (c j)
        (hg _ (hcf j)) (hg0 _ (hcf j)) (hiff _ (hcf j)) hy hn)
      hOH ((T (c j)).trans negZero) (c j) hg' hg0' hiff' (hθ (some j)) (hχ j) (ha (some j))
      (hb (some j)) (ha' j) (hb' j) (hθs (some j)) (hχs j) (hχ1 j)
  choose Cj hCj hE using hext
  -- the final cut-off
  obtain ⟨ζ, hζ, hζs, -, Wζ, -, hOW, hζ1⟩ := exists_smooth_cutoff hclc hYo hOR
  have hζc : HasCompactSupport ζ :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hYb.subset hζs)
  obtain ⟨aζ, bζ, haζ, hbζ⟩ := exists_bounds_of_contDiff hζ hζc
  set C1 : ℝ≥0∞ := ∑ j, Cj j + ((a none : ℝ≥0∞) + b none)
  refine ⟨((aζ : ℝ≥0∞) + bζ) * C1, ?_, fun u => ?_⟩
  · refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2
      fun j _ => hCj j, by simp⟩)
  set X := eLpNorm u.toFun p (volume.restrict O)
  set Z := eLpNorm u.grad p (volume.restrict O)
  choose E hEae hEn hEg using fun j => hE j u
  obtain ⟨F₀, hF₀, -, hF₀n, hF₀g⟩ := W1p.smulLocal hp hOo hOb u (hθ none) (ha none) (hb none)
    hYo (fun y hy => hθs none hy.2)
  obtain ⟨S, hS, hSg⟩ := W1p.exists_sum hYo hYb Finset.univ fun j => (E j).restrict (subset_univ Y)
  set S' := W1p.addW hYo hYb S F₀
  obtain ⟨w, hw, -, hwn, hwg⟩ := W1p.smulLocal hp hYo hYb S' hζ haζ hbζ isOpen_univ
    (fun y hy => hζs hy.2)
  -- bounds on `S'`
  have hS1 : eLpNorm S.toFun p (volume.restrict Y) ≤ ∑ j, Cj j * X := by
    rw [hS]
    refine (eLpNorm_sum_le (fun j _ => ((E j).memLp.1.mono_measure
      (by rw [Measure.restrict_univ]; exact Measure.restrict_le_self))) hp1).trans
      (Finset.sum_le_sum fun j _ => ?_)
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hEn j)
  have hSg1 : eLpNorm S.grad p (volume.restrict Y) ≤ ∑ j, Cj j * (X + Z) := by
    rw [hSg]
    refine (eLpNorm_sum_le (fun j _ => ((E j).memLp_grad.1.mono_measure
      (by rw [Measure.restrict_univ]; exact Measure.restrict_le_self))) hp1).trans
      (Finset.sum_le_sum fun j _ => ?_)
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hEg j)
  have hS'1 : eLpNorm S'.toFun p (volume.restrict Y) ≤ C1 * (X + Z) := by
    calc eLpNorm (S.toFun + F₀.toFun) p (volume.restrict Y)
        ≤ eLpNorm S.toFun p (volume.restrict Y) + eLpNorm F₀.toFun p (volume.restrict Y) :=
          eLpNorm_add_le S.memLp.1 F₀.memLp.1 hp1
      _ ≤ ∑ j, Cj j * (X + Z) + ((a none : ℝ≥0∞) + b none) * (X + Z) := by
          gcongr
          · exact hS1.trans (Finset.sum_le_sum fun j _ => by gcongr; exact le_self_add)
          · exact hF₀n.trans (by gcongr <;> first | exact le_self_add | exact le_self_add)
      _ = C1 * (X + Z) := by simp only [C1, add_mul, Finset.sum_mul]
  have hS'2 : eLpNorm S'.grad p (volume.restrict Y) ≤ C1 * (X + Z) := by
    calc eLpNorm (S.grad + F₀.grad) p (volume.restrict Y)
        ≤ eLpNorm S.grad p (volume.restrict Y) + eLpNorm F₀.grad p (volume.restrict Y) :=
          eLpNorm_add_le (ε := Mat m N) (f := S.grad) (g := F₀.grad) S.memLp_grad.1
            F₀.memLp_grad.1 hp1
      _ ≤ ∑ j, Cj j * (X + Z) + ((a none : ℝ≥0∞) + b none) * (X + Z) := by
          gcongr
          exact hF₀g.trans (le_add_mul_add _ _ _ _)
      _ = C1 * (X + Z) := by simp only [C1, add_mul, Finset.sum_mul]
  refine ⟨w, fun y hy => ?_, ?_, ?_, ?_⟩
  · rw [hw y (mem_univ y), image_eq_zero_of_notMem_tsupport (fun h => hy (hζs h)), zero_smul]
  · have hall : ∀ᵐ y ∂volume.restrict O, ∀ j, (E j).toFun y = θ (some j) y • u.toFun y :=
      ae_all_iff.2 hEae
    filter_upwards [hall, ae_restrict_mem hOm] with y hy hyO
    rw [hw y (mem_univ y), hζ1 y (hOW (subset_closure hyO)), one_smul]
    show S.toFun y + F₀.toFun y = u.toFun y
    rw [hS, hF₀ y (subset_closure.trans hOR hyO), Finset.sum_apply]
    have h1 := hθ1 y (self_subset_cthickening _ (subset_closure hyO))
    rw [Fintype.sum_option] at h1
    simp only [W1p.restrict, hy, ← Finset.sum_smul, ← add_smul]
    rw [add_comm, h1, one_smul]
  · rw [← Measure.restrict_univ (μ := volume)]
    refine hwn.trans ?_
    calc (aζ : ℝ≥0∞) * eLpNorm S'.toFun p (volume.restrict Y) ≤ aζ * (C1 * (X + Z)) := by
          gcongr
      _ ≤ ((aζ : ℝ≥0∞) + bζ) * C1 * (X + Z) := by
          rw [mul_assoc]; gcongr; exact le_self_add
  · rw [← Measure.restrict_univ (μ := volume)]
    refine hwg.trans ?_
    calc (aζ : ℝ≥0∞) * eLpNorm S'.grad p (volume.restrict Y) +
          bζ * eLpNorm S'.toFun p (volume.restrict Y) ≤
          aζ * (C1 * (X + Z)) + bζ * (C1 * (X + Z)) := by gcongr
      _ = ((aζ : ℝ≥0∞) + bζ) * C1 * (X + Z) := by ring

/-- A bounded set lies in a cube centred at `0`. -/
theorem exists_closure_subset_cube {O : Set (Sp N)} (hOb : Bornology.IsBounded O) :
    ∃ R : ℝ, closure O ⊆ cube R 0 := by
  obtain ⟨r, hr⟩ := hOb.closure.subset_closedBall (0 : Sp N)
  refine ⟨2 * |r| + 1, fun y hy i _ => ?_⟩
  have h := (norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 (hr hy))
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
  constructor <;> linarith [le_abs_self r]

/-- **The Rellich–Kondrachov theorem** (`CitedRellich`) on a bounded open set with Lipschitz
boundary, for `1 < p < ∞` (the article assumes `p > 1`; with a `W^{1,p}` limit the statement
fails for `p = 1`). -/
theorem citedRellich_ofReal [NeZero N] {p : ℝ} (hp : 1 < p) {O : Set (Sp N)} (hOo : IsOpen O)
    (hOb : Bornology.IsBounded O) (hLip : HasLipschitzBoundary O) :
    CitedRellich (m := m) (ENNReal.ofReal p) O := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  set q := ENNReal.ofReal p
  obtain ⟨R, hOR⟩ := exists_closure_subset_cube hOb
  obtain ⟨C, hC, hext⟩ := exists_extension_domain (m := m) (p := q) ENNReal.ofReal_ne_top hOo hOb
    hLip hOR
  intro u ⟨M, hM, hbd⟩
  choose E hE0 hEae hEn hEg using fun n => hext (u n)
  have hW : ∀ n, ((E n).toFun, (E n).grad) ∈ W1p0 q (cube R 0) := fun n =>
    ⟨hE0 n, by simpa using (E n).memLp, by simpa using (E n).memLp_grad, (E n).weak⟩
  set M' : ℝ := (C * (M + M)).toReal
  have hM't : C * (M + M) ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨hM.ne, hM.ne⟩)
  have hb : ∀ n, C * (eLpNorm (u n).toFun q (volume.restrict O) +
      eLpNorm (u n).grad q (volume.restrict O)) ≤ ENNReal.ofReal M' := fun n => by
    rw [ENNReal.ofReal_toReal hM't]
    gcongr
    exacts [(hbd n).1, (hbd n).2]
  obtain ⟨φ, hφ, v, hv, hconv⟩ := rellich_W1p0 hp.le (fun n => ((E n).toFun, (E n).grad)) hW
    (fun n => (hEn n).trans (hb n)) (fun n => (hEg n).trans (hb n))
  have hconvO : Tendsto (fun n => eLpNorm ((u (φ n)).toFun - v) q (volume.restrict O)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
      fun n => ?_
    have heq : (u (φ n)).toFun - v =ᵐ[volume.restrict O] (E (φ n)).toFun - v :=
      (hEae (φ n)).symm.sub EventuallyEq.rfl
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  obtain ⟨w, hw⟩ := exists_W1p_of_tendsto hp hOo hOb (fun n => u (φ n)) v
    (hv.mono_measure Measure.restrict_le_self) hconvO ENNReal.toReal_nonneg (M := M.toReal)
    (fun n => by rw [ENNReal.ofReal_toReal hM.ne]; exact (hbd (φ n)).2)
  exact ⟨φ, hφ, w, by simpa [hw] using hconvO⟩

/-- `CitedRellich` for `1 < p < ∞`, `p : ℝ≥0∞`. -/
theorem citedRellich [NeZero N] {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) {O : Set (Sp N)}
    (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (hLip : HasLipschitzBoundary O) :
    CitedRellich (m := m) p O := by
  have h := citedRellich_ofReal (m := m) (p := p.toReal) (by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1) hOo hOb hLip
  rwa [ENNReal.ofReal_toReal hp] at h

end StochHomog
