import StochHomog.StrongConnectedness
import Homogenization.DensityZaff

/-!
# From cubes to `L¹(O)`: the density argument at the end of the proof of Lemma 3.15 (C₁)

If `𝓛ᴺ(O_ε ∩ Q) → ϱ 𝓛ᴺ(Q)` for every open cube `Q ⊆ O`, then `𝟙_{O_ε} ⇀* ϱ` in `L^∞(O)`, i.e.
`(C₁^ω)` holds. The paper uses the density of step functions on cubes in `L¹(O)`; here the
argument goes through open sets (Vitali covering by disjoint cubes), measurable sets (outer
regularity) and integrable functions (`Integrable.induction`), which is the same density
argument organized differently.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N : ℕ}

section

variable {O : Set (Sp N)} {Oe : ℝ → Set (Sp N)} {ϱ : ℝ}

/-- Step 1: open subsets of `O` (Vitali covering by disjoint cubes and dominated convergence). -/
theorem tendsto_volume_inter_open (hOb : Bornology.IsBounded O)
    (hOem : ∀ ε, MeasurableSet (Oe ε))
    (hcube : ∀ (ρ : ℝ) (x : Sp N), 0 < ρ → cube ρ x ⊆ O →
      Tendsto (fun ε => volume.real (Oe ε ∩ cube ρ x)) (𝓝[>] 0) (𝓝 (ϱ * volume.real (cube ρ x))))
    {U : Set (Sp N)} (hUo : IsOpen U) (hUO : U ⊆ O) :
    Tendsto (fun ε => volume.real (Oe ε ∩ U)) (𝓝[>] 0) (𝓝 (ϱ * volume.real U)) := by
  obtain ⟨u, huc, hu, hud, hnull⟩ := exists_vitali_cells hUo (δ := 1) one_pos
  have : Countable u := huc.to_subtype
  set Q : Sp N × ℝ → Set (Sp N) := fun a => cube (2 * a.2) a.1
  have hQm : ∀ a, MeasurableSet (Q a) := fun a => (isOpen_cube _ _).measurableSet
  have hUeq : ∀ V : Set (Sp N), MeasurableSet V →
      volume (V ∩ U) = ∑' a : u, volume (V ∩ Q a) := by
    intro V hV
    have hsub : (⋃ a ∈ u, Q a) ⊆ U := iUnion₂_subset fun a ha => (hu a ha).2.2
    have h1 : volume (V ∩ U) = volume (V ∩ ⋃ a ∈ u, Q a) := by
      refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ hsub))
      calc volume (V ∩ U) ≤ volume ((V ∩ ⋃ a ∈ u, Q a) ∪ (U \ ⋃ a ∈ u, Q a)) := by
            refine measure_mono fun y hy => ?_
            by_cases h : y ∈ ⋃ a ∈ u, Q a
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr ⟨hy.2, h⟩
        _ ≤ volume (V ∩ ⋃ a ∈ u, Q a) + volume (U \ ⋃ a ∈ u, Q a) := measure_union_le _ _
        _ = volume (V ∩ ⋃ a ∈ u, Q a) := by rw [hnull, add_zero]
    rw [h1, inter_iUnion₂, measure_biUnion huc
      (fun a ha b hb hab => (hud ha hb hab).mono inter_subset_right inter_subset_right)
      (fun a _ => hV.inter (hQm a))]
  have hfin : ∀ (V : Set (Sp N)) (a : u), volume (V ∩ Q a) ≠ ⊤ := fun V a =>
    ((measure_mono inter_subset_right).trans_lt (isBounded_cube _ _).measure_lt_top).ne
  have hsumQ : Summable fun a : u => volume.real (Q a) := by
    have h := hUeq univ MeasurableSet.univ
    simp only [univ_inter] at h
    refine ENNReal.summable_toReal ?_
    rw [← h]; exact ((measure_mono hUO).trans_lt hOb.measure_lt_top).ne
  have hreal : ∀ V : Set (Sp N), MeasurableSet V →
      volume.real (V ∩ U) = ∑' a : u, volume.real (V ∩ Q a) := by
    intro V hV
    rw [measureReal_def, hUeq V hV, ENNReal.tsum_toReal_eq (hfin V)]
    rfl
  have hU : volume.real U = ∑' a : u, volume.real (Q a) := by
    have := hreal univ MeasurableSet.univ
    simpa using this
  rw [hU, ← tsum_mul_left]
  simp_rw [hreal _ (hOem _)]
  refine tendsto_tsum_of_dominated_convergence hsumQ (fun a => ?_) ?_
  · have ha := hu a.1 a.2
    exact hcube _ _ (by linarith [ha.1]) (ha.2.2.trans hUO)
  · refine Eventually.of_forall fun ε a => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono inter_subset_right (hfin univ a |> fun h => by
      simpa using h)

/-- Step 2: measurable subsets of `O` (outer regularity). -/
theorem tendsto_volume_inter_measurable (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (hOem : ∀ ε, MeasurableSet (Oe ε)) (hϱ1 : ϱ ≤ 1) (hϱ0 : 0 ≤ ϱ)
    (hcube : ∀ (ρ : ℝ) (x : Sp N), 0 < ρ → cube ρ x ⊆ O →
      Tendsto (fun ε => volume.real (Oe ε ∩ cube ρ x)) (𝓝[>] 0) (𝓝 (ϱ * volume.real (cube ρ x))))
    {A : Set (Sp N)} (hAm : MeasurableSet A) (hAO : A ⊆ O) :
    Tendsto (fun ε => volume.real (Oe ε ∩ A)) (𝓝[>] 0) (𝓝 (ϱ * volume.real A)) := by
  have hAt : volume A ≠ ⊤ := ((measure_mono hAO).trans_lt hOb.measure_lt_top).ne
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨U', hAU', hU'o, -, hU'A⟩ :=
    hAm.exists_isOpen_sdiff_lt hAt (ε := ENNReal.ofReal (η / 3)) (by simpa using hη)
  set U := U' ∩ O
  have hUo : IsOpen U := hU'o.inter hOo
  have hAU : A ⊆ U := subset_inter hAU' hAO
  have hUA : volume.real (U \ A) < η / 3 := by
    have h : volume (U \ A) < ENNReal.ofReal (η / 3) :=
      (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans_lt hU'A
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (h.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).2 h
      |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hUt : volume U ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hOb.measure_lt_top).ne
  have hlim := tendsto_volume_inter_open hOb hOem hcube hUo inter_subset_right
  filter_upwards [Metric.tendsto_nhds.1 hlim (η / 3) (by positivity)] with ε hε
  rw [Real.dist_eq] at hε ⊢
  have hUAm : MeasurableSet (U \ A) := hUo.measurableSet.diff hAm
  have hsplitU : volume.real (Oe ε ∩ U) = volume.real (Oe ε ∩ A) +
      volume.real (Oe ε ∩ (U \ A)) := by
    have hunion : Oe ε ∩ U = (Oe ε ∩ A) ∪ (Oe ε ∩ (U \ A)) := by
      rw [← inter_union_distrib_left, union_sdiff_cancel hAU]
    rw [hunion, measureReal_union (disjoint_sdiff_right.mono inter_subset_right inter_subset_right)
      ((hOem ε).inter hUAm) (measure_ne_top_of_subset (inter_subset_right.trans hAU) hUt)
      (measure_ne_top_of_subset (inter_subset_right.trans sdiff_subset) hUt)]
  have hsplit : volume.real U = volume.real A + volume.real (U \ A) := by
    rw [← measureReal_union disjoint_sdiff_right hUAm (measure_ne_top_of_subset hAU hUt)
      (measure_ne_top_of_subset sdiff_subset hUt), union_sdiff_cancel hAU]
  have h1 : volume.real (Oe ε ∩ (U \ A)) ≤ volume.real (U \ A) :=
    measureReal_mono inter_subset_right (measure_ne_top_of_subset sdiff_subset hUt)
  have h2 : 0 ≤ volume.real (Oe ε ∩ (U \ A)) := measureReal_nonneg
  have h3 : 0 ≤ volume.real (U \ A) := measureReal_nonneg
  rw [abs_lt] at hε ⊢
  constructor <;> nlinarith [hε.1, hε.2]

end

/-- **Density argument** (end of the proof of Lemma 3.15 (C₁)): if `ϱ ∈ ]0,1]` and
`𝓛ᴺ(O_ε ∩ Q) → ϱ 𝓛ᴺ(Q)` for every open cube `Q ⊆ O`, then `(C₁^ω)` holds. -/
theorem hasDensity_of_cubes {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOem : ∀ ε, MeasurableSet (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O) {ϱ : ℝ}
    (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1)
    (hcube : ∀ (ρ : ℝ) (x : Sp N), 0 < ρ → cube ρ x ⊆ O →
      Tendsto (fun ε => volume.real (Oe ε ∩ cube ρ x)) (𝓝[>] 0) (𝓝 (ϱ * volume.real (cube ρ x)))) :
    HasDensity O Oe ϱ := by
  refine ⟨hϱ0, hϱ1, ?_⟩
  have : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hOb.measure_lt_top⟩
  -- the property, written with the measure `μ = 𝓛ᴺ⌊O`
  have hrw : ∀ (g : Sp N → ℝ) (ε : ℝ), ∫ x in Oe ε, g x = ∫ x in Oe ε, g x ∂(volume.restrict O) := by
    intro g ε
    rw [Measure.restrict_restrict (hOem ε), inter_eq_left.2 (hsub ε)]
  intro g hg
  simp_rw [hrw g]
  refine Integrable.induction (μ := volume.restrict O)
    (fun f => Tendsto (fun ε => ∫ x in Oe ε, f x ∂(volume.restrict O)) (𝓝[>] 0)
      (𝓝 (ϱ * ∫ x, f x ∂(volume.restrict O)))) ?_ ?_ ?_ ?_ hg
  · -- indicators
    intro c t ht _
    have hlim := tendsto_volume_inter_measurable hOo hOb hOem hϱ1 hϱ0.le hcube
      (ht.inter hOo.measurableSet) inter_subset_right
    have hL : ∀ ε, ∫ x in Oe ε, t.indicator (fun _ => c) x ∂(volume.restrict O) =
        volume.real (Oe ε ∩ (t ∩ O)) * c := by
      intro ε
      rw [integral_indicator_const _ ht, Measure.restrict_restrict (hOem ε),
        measureReal_restrict_apply ht, smul_eq_mul]
      congr 2; ext y; constructor
      · rintro ⟨hy1, hy2, -⟩; exact ⟨hy2, hy1, hsub ε hy2⟩
      · rintro ⟨hy1, hy2, hy3⟩; exact ⟨hy2, hy1, hy3⟩
    have hR : ∫ x, t.indicator (fun _ => c) x ∂(volume.restrict O) = volume.real (t ∩ O) * c := by
      rw [integral_indicator_const _ ht, measureReal_restrict_apply ht, smul_eq_mul]
    simp_rw [hL, hR, ← mul_assoc]
    exact hlim.mul_const c
  · -- sums
    intro f g _ hf hg hPf hPg
    simp only [Pi.add_apply]
    have hfO : ∀ ε, IntegrableOn f (Oe ε) (volume.restrict O) := fun ε => hf.integrableOn
    have hgO : ∀ ε, IntegrableOn g (Oe ε) (volume.restrict O) := fun ε => hg.integrableOn
    simp_rw [integral_add (hfO _) (hgO _), integral_add hf hg, mul_add]
    exact hPf.add hPg
  · -- closedness in `L¹`
    rw [← isSeqClosed_iff_isClosed]
    intro f g hf hfg
    simp only [mem_ofPred_eq] at hf ⊢
    rw [Metric.tendsto_nhds]
    intro η hη
    have hη3 : 0 < η / 3 := by positivity
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 hfg) (η / 3) hη3 |>.imp fun n hn => hn n le_rfl
    have hP := Metric.tendsto_nhds.1 (hf n) (η / 3) hη3
    -- `|∫_A (f - g)| ≤ ‖f - g‖_{L¹}`
    have hdist : ∀ A : Set (Sp N), MeasurableSet A →
        |∫ x in A, (f n : Sp N → ℝ) x ∂(volume.restrict O) - ∫ x in A, (g : Sp N → ℝ) x ∂(volume.restrict O)| ≤
          dist (f n) g := by
      intro A hA
      rw [← integral_sub (L1.integrable_coeFn (f n)).integrableOn
        (L1.integrable_coeFn g).integrableOn, Lp.dist_def (f n) g]
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
        ((L1.integrable_coeFn (f n)).sub (L1.integrable_coeFn g)), ENNReal.toReal_ofReal
        (integral_nonneg fun _ => norm_nonneg _)]
      calc |∫ x in A, ((f n : Sp N → ℝ) x - (g : Sp N → ℝ) x) ∂(volume.restrict O)|
          ≤ ∫ x in A, |(f n : Sp N → ℝ) x - (g : Sp N → ℝ) x| ∂(volume.restrict O) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x, |(f n : Sp N → ℝ) x - (g : Sp N → ℝ) x| ∂(volume.restrict O) :=
            setIntegral_le_integral ((L1.integrable_coeFn (f n)).sub
              (L1.integrable_coeFn g)).abs (Eventually.of_forall fun _ => abs_nonneg _)
        _ = _ := by congr 1
    have hdistO := hdist univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at hdistO
    filter_upwards [hP] with ε hε
    rw [Real.dist_eq] at hε ⊢
    have h1 := hdist (Oe ε) (hOem ε)
    have h2 : |ϱ * ∫ x, (f n : Sp N → ℝ) x ∂(volume.restrict O) -
        ϱ * ∫ x, (g : Sp N → ℝ) x ∂(volume.restrict O)| ≤ dist (f n) g := by
      rw [← mul_sub, abs_mul, abs_of_pos hϱ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hϱ1).trans hdistO
    calc |∫ x in Oe ε, (g : Sp N → ℝ) x ∂(volume.restrict O) - ϱ * ∫ x, (g : Sp N → ℝ) x ∂(volume.restrict O)|
        ≤ |∫ x in Oe ε, (f n : Sp N → ℝ) x ∂(volume.restrict O) -
              ∫ x in Oe ε, (g : Sp N → ℝ) x ∂(volume.restrict O)| +
            |∫ x in Oe ε, (f n : Sp N → ℝ) x ∂(volume.restrict O) -
              ϱ * ∫ x, (f n : Sp N → ℝ) x ∂(volume.restrict O)| +
            |ϱ * ∫ x, (f n : Sp N → ℝ) x ∂(volume.restrict O) -
              ϱ * ∫ x, (g : Sp N → ℝ) x ∂(volume.restrict O)| := by
          have e1 := abs_sub_le (∫ x in Oe ε, (g : Sp N → ℝ) x ∂(volume.restrict O))
            (∫ x in Oe ε, (f n : Sp N → ℝ) x ∂(volume.restrict O))
            (ϱ * ∫ x, (g : Sp N → ℝ) x ∂(volume.restrict O))
          have e2 := abs_sub_le (∫ x in Oe ε, (f n : Sp N → ℝ) x ∂(volume.restrict O))
            (ϱ * ∫ x, (f n : Sp N → ℝ) x ∂(volume.restrict O))
            (ϱ * ∫ x, (g : Sp N → ℝ) x ∂(volume.restrict O))
          have e3 := abs_sub_comm (∫ x in Oe ε, (g : Sp N → ℝ) x ∂(volume.restrict O))
            (∫ x in Oe ε, (f n : Sp N → ℝ) x ∂(volume.restrict O))
          linarith
      _ < η / 3 + η / 3 + η / 3 := by
          linarith [h1, h2]
      _ = η := by ring
  · -- a.e. congruence
    intro f g hfg _ hPf
    have h1 : ∀ ε, ∫ x in Oe ε, f x ∂(volume.restrict O) = ∫ x in Oe ε, g x ∂(volume.restrict O) :=
      fun ε => integral_congr_ae (ae_restrict_of_ae hfg)
    rw [integral_congr_ae hfg] at hPf
    simpa [h1] using hPf

end StochHomog
