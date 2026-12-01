import StochHomog.CitedFonseca
import StochHomog.CitedLscQc

/-!
# Proposition A.1 and Remark A.2 (properties of `𝒵L` and of `𝒵̂L`), for an arbitrary domain

Reusable statements on the envelopes of an integrand `L : ℝᴺ × 𝕄 → [0,∞]` (no `ω`, no
perforation, no growth condition, **no measurability of `L`**). With
`ZU L₀ U ξ = inf { ∫_U L₀(ξ + ∇φ) : φ ∈ W^{1,∞}_0(U;ℝᵐ) }` (so that `𝒵L(x,·) = ZU (L x) Y`) and
`Zaff L₀ = 𝒵̂L₀` (the library `Homogenization`, `Aff₀` test functions):

* **Proposition A.1 (a)** (`prop_A1_a`): for every bounded open `D ≠ ∅` with `𝓛ᴺ(∂D) = 0`,
  `𝒵L(x,ξ) = inf { ⨍_D L(x,ξ+∇φ) : φ ∈ W^{1,∞}_0(D;ℝᵐ) }`. The inequality `≤` holds for every
  bounded open `D` (`ZU_le_volume_mul`, gluing of rescaled copies on a Vitali covering of `D` by
  cubes); `≥` uses a Vitali packing of `Y` by homothetic copies of `D` (`exists_W1inf0_copy`).
* **Proposition A.1 (b)** (`prop_A1_b`): if `𝒵L(x,·)` is finite, it is rank-one convex.
* **Proposition A.1 (c)** (`prop_A1_c`): if `𝒵L(x,·)` is finite, it is continuous.
* **Proposition A.1 (d)** (`prop_A1_d`): for `D` as in (a) and `φ ∈ Aff₀(D;ℝᵐ)`,
  `𝒵L(x,ξ) ≤ ⨍_D 𝒵L(x,ξ+∇φ)`.
* **Remark A.2** (`remark_A2`): (a)–(d) for `𝒵̂L`, and `𝒵̂𝒵L = 𝒵L` (`Zaff_ZU_eq`).

(b), (c), (d) are obtained from `𝒵̂𝒵L = 𝒵L` (`Zaff_ZU_eq`, `CitedFonseca.lean`) and the
properties of `𝒵̂` proved in the library (`Zaff_rankOneConvexOn`, `citedZaffLocLip`,
`aff0_domainIndependence`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Domain independence for `W^{1,∞}_0` test functions -/

/-- Copy a `W^{1,∞}_0(D)` test into the unit cube by a Vitali packing of translated homothetic
copies of `D` (Lipschitz version of `exists_domain_copy_competitor`). -/
theorem exists_W1inf0_copy (L : Mat m N → ℝ≥0∞) {D : Set (Sp N)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDne : D.Nonempty)
    (hDf : volume (frontier D) = 0) {φ : Sp N → Tgt m} (hφ : φ ∈ W1inf0 D)
    (ξ : Mat m N) :
    ∃ Φ ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)),
      ∫⁻ y in cube 1 0, L (ξ + fderiv ℝ Φ y) =
        (volume D)⁻¹ * ∫⁻ y in D, L (ξ + fderiv ℝ φ y) := by
  classical
  obtain ⟨u, hu_count, hu, hud, hKcover⟩ := exists_vitali_domain_copies hD hDb hDne hDf
  let x₀ := Classical.choose hDne
  let _ : Countable u := hu_count.to_subtype
  obtain ⟨⟨Kφ, hφLip⟩, hφ0⟩ := hφ
  have hvolDtop : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hvolDpos : 0 < volume D := volume_pos_of_isOpen_nonempty hD hDne
  let O : u → Set (Sp N) := fun p => affMap p.1.2 (p.1.1 - p.1.2 • x₀) ⁻¹' D
  let ρ : u → ℝ := fun p => p.1.2
  let c : u → Sp N := fun p => p.1.1 - p.1.2 • x₀
  have hρ : ∀ p, 0 < ρ p := fun p => (hu p.1 p.2).1
  have hOopen : ∀ p, IsOpen (O p) := fun p => hD.preimage (continuous_affMap (hρ p) (c p))
  have hOK : ∀ p, O p ⊆ affMap (ρ p) (c p) ⁻¹' closure D := fun p y hy => subset_closure hy
  have hOY : ∀ p, O p ⊆ cube 1 0 := fun p => (hOK p).trans (hu p.1 p.2).2
  have hOd : Pairwise fun p q => Disjoint (O p) (O q) := by
    intro p q hpq
    exact (hud p.2 q.2 (fun h => hpq (Subtype.ext h))).mono (hOK p) (hOK q)
  have hnull : ∀ p (S : Set (Sp N)), volume S = 0 →
      volume (affMap (ρ p) (c p) ⁻¹' S) = 0 := by
    intro p S hS
    rw [volume_preimage_affMap (hρ p) (c p), hS, mul_zero]
  have hOcover : volume (cube 1 0 \ ⋃ p, O p) = 0 := by
    have hKcover' : volume (cube 1 0 \ ⋃ p : u,
        affMap (ρ p) (c p) ⁻¹' closure D) = 0 := by
      rw [← hKcover]
      congr 1
      rw [biUnion_eq_iUnion]
    have hbad : ∀ p, volume ((affMap (ρ p) (c p) ⁻¹' closure D) \ O p) = 0 := by
      intro p
      have heq : (affMap (ρ p) (c p) ⁻¹' closure D) \ O p =
          affMap (ρ p) (c p) ⁻¹' frontier D := by
        rw [show O p = affMap (ρ p) (c p) ⁻¹' D by rfl, ← preimage_sdiff, hD.frontier_eq]
      rw [heq]
      exact hnull p _ hDf
    refine measure_mono_null (t := (cube 1 0 \ ⋃ p, affMap (ρ p) (c p) ⁻¹' closure D) ∪
      ⋃ p, ((affMap (ρ p) (c p) ⁻¹' closure D) \ O p)) ?_
      (measure_union_null hKcover' (measure_iUnion_null hbad))
    intro y hy
    by_cases hyK : y ∈ ⋃ p, affMap (ρ p) (c p) ⁻¹' closure D
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hyK
      exact Or.inr (mem_iUnion.2 ⟨p, hp, fun hyO => hy.2 (mem_iUnion.2 ⟨p, hyO⟩)⟩)
    · exact Or.inl ⟨hy.1, hyK⟩
  let f : u → Sp N → Tgt m := fun p => zcopy φ (ρ p) (c p)
  have hfLip : ∀ p, LipschitzWith Kφ (f p) := fun p => zcopy_lipschitz (hρ p) (c p) hφLip
  have hf0 : ∀ p y, y ∉ O p → f p y = 0 := by
    intro p y hy
    change zcopy φ (ρ p) (c p) y = 0
    simp only [zcopy]
    rw [hφ0 (affMap (ρ p) (c p) y) hy, smul_zero]
  let Φ : Sp N → Tgt m := fun y => ∑' p, f p y
  have hΦLip : LipschitzWith Kφ Φ := lipschitzWith_tsum_cells hOopen hOd hfLip hf0
  have hΦloc : ∀ p y, y ∈ O p → Φ =ᶠ[𝓝 y] f p := by
    intro p y hy
    filter_upwards [(hOopen p).mem_nhds hy] with z hz
    exact tsum_cells_of_mem hOd hf0 hz
  have hΦW : Φ ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) := by
    refine ⟨⟨Kφ, hΦLip⟩, fun y hy => ?_⟩
    exact tsum_cells_of_notMem hf0 fun p hp => hy (hOY p hp)
  have hOae : cube 1 0 =ᵐ[volume] ⋃ p, O p :=
    ae_eq_set.2 ⟨hOcover, measure_mono_null (t := (∅ : Set (Sp N))) (by
      intro y hy
      obtain ⟨p, hp⟩ := mem_iUnion.1 hy.1
      exact hy.2 (hOY p hp)) (by simp)⟩
  have hscaleSum : (∑' p, ENNReal.ofReal ((ρ p) ^ N)) * volume D = 1 := by
    have hvolUnion : volume (⋃ p, O p) = 1 := by
      calc volume (⋃ p, O p) = volume (cube 1 0) := (measure_congr hOae).symm
        _ = 1 := by rw [volume_cube]; norm_num
    have hvolPieces : volume (⋃ p, O p) = (∑' p, ENNReal.ofReal ((ρ p) ^ N)) * volume D := by
      rw [measure_iUnion hOd fun p => (hOopen p).measurableSet]
      calc (∑' p, volume (O p)) = ∑' p, ENNReal.ofReal ((ρ p) ^ N) * volume D := by
            refine tsum_congr fun p => ?_
            rw [show O p = affMap (ρ p) (c p) ⁻¹' D by rfl,
              volume_preimage_affMap (hρ p) (c p)]
        _ = (∑' p, ENNReal.ofReal ((ρ p) ^ N)) * volume D := by rw [← ENNReal.tsum_mul_right]
    exact hvolPieces.symm.trans hvolUnion
  have hscale : (∑' p, ENNReal.ofReal ((ρ p) ^ N)) = (volume D)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left hscaleSum
  refine ⟨Φ, hΦW, ?_⟩
  have hI : ∫⁻ y in cube 1 0, L (ξ + fderiv ℝ Φ y) =
      ∑' p, ∫⁻ y in O p, L (ξ + fderiv ℝ (f p) y) := by
    rw [setLIntegral_congr hOae, lintegral_iUnion (fun p => (hOopen p).measurableSet) hOd]
    refine tsum_congr fun p => ?_
    exact setLIntegral_congr_fun (hOopen p).measurableSet fun y hy => by
      rw [(hΦloc p y hy).fderiv_eq]
  rw [hI]
  have hT : ∀ p : u, ∫⁻ y in O p, L (ξ + fderiv ℝ (f p) y) =
      ENNReal.ofReal ((ρ p) ^ N) * ∫⁻ y in D, L (ξ + fderiv ℝ φ y) := fun p => by
    rw [show O p = affMap (ρ p) (c p) ⁻¹' D by rfl,
      lintegral_zcopy_set (ρ := ρ p) (c := c p) (hρ := hρ p) hD.measurableSet L φ ξ]
  rw [tsum_congr hT, ENNReal.tsum_mul_right, hscale]

/-- `ZU L D ξ ≤ |D| ZU L Y ξ` for every bounded open `D` (gluing of rescaled copies on a Vitali
covering of `D` by cubes; no condition on `∂D`). -/
theorem ZU_le_volume_mul [NeZero N] (L : Mat m N → ℝ≥0∞) {D : Set (Sp N)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hD0 : volume D ≠ 0) (ξ : Mat m N) :
    ZU L D ξ ≤ volume D * ZU L (cube 1 0) ξ := by
  have hDt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  simp only [ZU]
  rw [ENNReal.mul_iInf_of_ne hD0 hDt]
  refine le_iInf fun φ => ?_
  rw [ENNReal.mul_iInf_of_ne hD0 hDt]
  refine le_iInf fun hφ => ?_
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  obtain ⟨F, hFL, hF0, -, -, hFint⟩ := exists_glue_cells hD hK h0 one_pos
  exact (iInf₂_le F ⟨⟨K, hFL⟩, hF0⟩).trans (le_of_eq (hFint L ξ))

/-- `|D| ZU L Y ξ ≤ ZU L D ξ` for every bounded open `D ≠ ∅` with `𝓛ᴺ(∂D) = 0`. -/
theorem ZU_cube_le_inv_mul (L : Mat m N → ℝ≥0∞) {D : Set (Sp N)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDne : D.Nonempty) (hDf : volume (frontier D) = 0)
    (ξ : Mat m N) :
    ZU L (cube 1 0) ξ ≤ (volume D)⁻¹ * ZU L D ξ := by
  have hD0 : volume D ≠ 0 := ne_of_gt (volume_pos_of_isOpen_nonempty hD hDne)
  have hDt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hi0 : (volume D)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hDt
  have hit : (volume D)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hD0
  simp only [ZU]
  rw [ENNReal.mul_iInf_of_ne hi0 hit]
  refine le_iInf fun φ => ?_
  rw [ENNReal.mul_iInf_of_ne hi0 hit]
  refine le_iInf fun hφ => ?_
  obtain ⟨Φ, hΦ, hΦint⟩ := exists_W1inf0_copy L hD hDb hDne hDf hφ ξ
  exact (iInf₂_le Φ hΦ).trans (le_of_eq hΦint)

/-- **Domain independence** of `ZU`: `|D|⁻¹ ZU L D ξ = ZU L Y ξ`. -/
theorem ZU_domainIndependence [NeZero N] (L : Mat m N → ℝ≥0∞) {D : Set (Sp N)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDne : D.Nonempty)
    (hDf : volume (frontier D) = 0) (ξ : Mat m N) :
    (volume D)⁻¹ * ZU L D ξ = ZU L (cube 1 0) ξ := by
  have hD0 : volume D ≠ 0 := ne_of_gt (volume_pos_of_isOpen_nonempty hD hDne)
  have hDt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  refine le_antisymm ?_ (ZU_cube_le_inv_mul L hD hDb hDne hDf ξ)
  calc (volume D)⁻¹ * ZU L D ξ ≤ (volume D)⁻¹ * (volume D * ZU L (cube 1 0) ξ) := by
        gcongr; exact ZU_le_volume_mul L hD hDb hD0 ξ
    _ = ZU L (cube 1 0) ξ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul]

/-! ### Proposition A.1 -/

/-- **Proposition A.1 (a)**: for every bounded open `D ≠ ∅` with `𝓛ᴺ(∂D) = 0`,
`𝒵L(x,ξ) = inf { ⨍_D L(x,ξ+∇φ) : φ ∈ W^{1,∞}_0(D;ℝᵐ) }`. -/
theorem prop_A1_a [NeZero N] (L : Sp N → Mat m N → ℝ≥0∞) {D : Set (Sp N)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDne : D.Nonempty) (hDf : volume (frontier D) = 0)
    (x : Sp N) (ξ : Mat m N) :
    Zenv L x ξ = ⨅ φ ∈ (W1inf0 D : Set (Sp N → Tgt m)),
      (volume D)⁻¹ * ∫⁻ y in D, L x (ξ + fderiv ℝ φ y) := by
  have hD0 : volume D ≠ 0 := ne_of_gt (volume_pos_of_isOpen_nonempty hD hDne)
  have hDt : volume D ≠ ⊤ := hDb.measure_lt_top.ne
  have hi0 : (volume D)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hDt
  have hit : (volume D)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hD0
  rw [Zenv_eq_ZU, ← ZU_domainIndependence (L x) hD hDb hDne hDf ξ, ZU,
    ENNReal.mul_iInf_of_ne hi0 hit]
  refine iInf_congr fun φ => ?_
  rw [ENNReal.mul_iInf_of_ne hi0 hit]

/-- `𝒵L(x,·) = 𝒵̂(𝒵L(x,·))`, with `𝒵L(x,·) = ZU (L x) Y`. -/
theorem Zenv_eq_Zaff (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) :
    Zenv L x = Zaff (Zenv L x) := by
  have h : Zenv L x = ZU (L x) (cube 1 0) := funext (Zenv_eq_ZU L x)
  rw [h, Zaff_ZU_eq]

/-- **Proposition A.1 (b)**: if `𝒵L(x,·)` is finite, it is rank-one convex (no measurability
of `L`). -/
theorem prop_A1_b (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) (hfin : ∀ ξ, Zenv L x ξ ≠ ⊤) :
    RankOneConvexOn univ (Zenv L x) := by
  have hdom : interior (dom (Zaff (Zenv L x))) = univ := by
    rw [← Zenv_eq_Zaff]
    have : dom (Zenv L x) = univ := eq_univ_of_forall fun ξ => lt_top_iff_ne_top.2 (hfin ξ)
    rw [this, interior_univ]
  have := Zaff_rankOneConvexOn (Zenv L x)
  rw [hdom, ← Zenv_eq_Zaff] at this
  exact this

/-- A finite `[0,∞]`-valued function whose real part is locally Lipschitz is continuous. -/
theorem continuous_of_locLip_toReal {f : Mat m N → ℝ≥0∞} (hfin : ∀ ξ, f ξ ≠ ⊤)
    (h : ∀ ξ, ∃ K : ℝ≥0, ∃ s ∈ 𝓝 ξ, LipschitzOnWith K (fun ζ => (f ζ).toReal) s) :
    Continuous f := by
  have heq : f = fun ζ => ENNReal.ofReal (f ζ).toReal :=
    funext fun ζ => (ENNReal.ofReal_toReal (hfin ζ)).symm
  rw [heq]
  refine ENNReal.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun ξ => ?_)
  obtain ⟨K, s, hs, hK⟩ := h ξ
  exact (hK.continuousOn.continuousAt hs)

/-- **Proposition A.1 (c)**: if `𝒵L(x,·)` is finite, it is continuous (no growth condition, no
measurability of `L`). -/
theorem prop_A1_c (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) (hfin : ∀ ξ, Zenv L x ξ ≠ ⊤) :
    Continuous (Zenv L x) := by
  refine continuous_of_locLip_toReal hfin fun ξ => ?_
  have hξ : ξ ∈ interior (dom (Zaff (Zenv L x))) := by
    rw [← Zenv_eq_Zaff]
    have : dom (Zenv L x) = univ := eq_univ_of_forall fun ξ => lt_top_iff_ne_top.2 (hfin ξ)
    rw [this, interior_univ]; trivial
  obtain ⟨K, s, hs, hK⟩ := citedZaffLocLip (Zenv L x) ξ hξ
  rw [← Zenv_eq_Zaff] at hK
  exact ⟨K, s, hs, hK⟩

/-- **Proposition A.1 (d)**: for every bounded open `D ≠ ∅` with `𝓛ᴺ(∂D) = 0` and every
`φ ∈ Aff₀(D;ℝᵐ)`, `𝒵L(x,ξ) ≤ ⨍_D 𝒵L(x,ξ+∇φ)`. -/
theorem prop_A1_d (L : Sp N → Mat m N → ℝ≥0∞) {D : Set (Sp N)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDne : D.Nonempty) (hDf : volume (frontier D) = 0)
    (x : Sp N) (ξ : Mat m N) {φ : Sp N → Tgt m} (hφ : φ ∈ Aff0 D) :
    Zenv L x ξ ≤ (volume D)⁻¹ * ∫⁻ y in D, Zenv L x (ξ + fderiv ℝ φ y) := by
  have h := aff0_domainIndependence (Zenv L x) hD hDb hDne hDf ξ
  rw [← Zenv_eq_Zaff] at h
  rw [← h]
  gcongr
  exact iInf₂_le φ hφ

/-! ### Remark A.2: the same properties for `𝒵̂L` -/

/-- **Remark A.2**: Proposition A.1 (a)–(d) with `𝒵̂L` (here `Zaff L₀`, for `L₀ = L(x,·)`) in
place of `𝒵L`, and `𝒵̂𝒵L = 𝒵L`. -/
theorem remark_A2 (L₀ : Mat m N → ℝ≥0∞) :
    -- (a) domain independence for `Aff₀` test functions
    (∀ D : Set (Sp N), IsOpen D → Bornology.IsBounded D → D.Nonempty →
      volume (frontier D) = 0 → ∀ ξ, Zaff L₀ ξ = (volume D)⁻¹ * Yt (fun _ => L₀) D ξ) ∧
    -- (b) rank-one convexity if finite
    ((∀ ξ, Zaff L₀ ξ ≠ ⊤) → RankOneConvexOn univ (Zaff L₀)) ∧
    -- (c) continuity if finite
    ((∀ ξ, Zaff L₀ ξ ≠ ⊤) → Continuous (Zaff L₀)) ∧
    -- (d) `𝒵̂L(ξ) ≤ ⨍_D 𝒵̂L(ξ+∇φ)` for `φ ∈ Aff₀(D)`
    (∀ D : Set (Sp N), IsOpen D → Bornology.IsBounded D → D.Nonempty →
      volume (frontier D) = 0 → ∀ ξ, ∀ φ ∈ (Aff0 D : Set (Sp N → Tgt m)),
        Zaff L₀ ξ ≤ (volume D)⁻¹ * ∫⁻ y in D, Zaff L₀ (ξ + fderiv ℝ φ y)) := by
  have hint : (∀ ξ, Zaff L₀ ξ ≠ ⊤) → interior (dom (Zaff L₀)) = univ := fun hfin => by
    have : dom (Zaff L₀) = univ := eq_univ_of_forall fun ξ => lt_top_iff_ne_top.2 (hfin ξ)
    rw [this, interior_univ]
  refine ⟨fun D hD hDb hDne hDf ξ => (aff0_domainIndependence L₀ hD hDb hDne hDf ξ).symm,
    fun hfin => ?_, fun hfin => ?_, fun D hD hDb hDne hDf ξ φ hφ => ?_⟩
  · have := Zaff_rankOneConvexOn L₀
    rwa [hint hfin] at this
  · refine continuous_of_locLip_toReal hfin fun ξ => ?_
    exact citedZaffLocLip L₀ ξ (by rw [hint hfin]; trivial)
  · have h := aff0_domainIndependence (Zaff L₀) hD hDb hDne hDf ξ
    rw [Zaff_Zaff] at h
    rw [← h]
    gcongr
    exact iInf₂_le φ hφ

/-- **Remark A.2**, last assertion: `𝒵̂𝒵L = 𝒵L`, i.e. Proposition A.1 (d) on the unit cell. -/
theorem remark_A2_ZaffZenv (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) :
    Zaff (Zenv L x) = Zenv L x := (Zenv_eq_Zaff L x).symm

end StochHomog
