import StochHomog.Application
import Homogenization.DensityZaff
import Homogenization.RankOne
import Homogenization.Step3

/-!
# Proof of the cited Proposition `FonsecaProperties`(b)

`CitedFonsecaRankOne`: if `𝒵L(x,·)` is finite, then it is rank-one convex.

* `ZU L U ξ = inf_{φ ∈ W^{1,∞}_0(U)} ∫_U L(ξ + ∇φ)`; translation invariance (`ZU_preimage_add_eq`),
  hence `𝒵L(x,·) = ZU (L x) (cube 1 0)` (`Zenv_eq_ZU`);
* **Proposition `FonsecaProperties`(d) on the unit cell** (`ZU_le_lintegral_Aff0`): for
  `ψ ∈ Aff₀(Y)`, `𝒵L(ξ) ≤ ∫_Y 𝒵L(ξ + ∇ψ)`. Each affine piece `V_l` of `ψ` is covered, up to a null
  set, by disjoint cubes (Vitali); on each cube one glues a rescaled copy of an `η`-optimal
  `φ_l ∈ W^{1,∞}_0(Y)` for `𝒵L(ξ + ζ_l)`; the glued function stays Lipschitz and `∇` is computed
  a.e. (Rademacher);
* hence `𝒵_aff(𝒵L) = 𝒵L` (`Zaff_ZU_eq`), and the rank-one convexity of `𝒵_aff` on the interior of
  its domain (library `Homogenization.Zaff_rankOneConvexOn`) gives (b) (`citedFonsecaRankOne`).

No measurability of `L` is used.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- `ZU L U ξ = inf_{φ ∈ W^{1,∞}_0(U;ℝᵐ)} ∫_U L(ξ + ∇φ)`. -/
noncomputable def ZU (L : Mat m N → ℝ≥0∞) (U : Set (Sp N)) (ξ : Mat m N) : ℝ≥0∞ :=
  ⨅ φ ∈ (W1inf0 U : Set (Sp N → Tgt m)), ∫⁻ y in U, L (ξ + fderiv ℝ φ y)

theorem comp_add_mem_W1inf0 {U : Set (Sp N)} {φ : Sp N → Tgt m} (hφ : φ ∈ W1inf0 U) (a : Sp N) :
    (fun y => φ (y + a)) ∈ W1inf0 ((· + a) ⁻¹' U) := by
  obtain ⟨⟨K, hK⟩, h0⟩ := hφ
  refine ⟨⟨K, ?_⟩, fun y hy => h0 _ hy⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_add_right] using hK.dist_le_mul (x + a) (y + a)

theorem ZU_preimage_add (L : Mat m N → ℝ≥0∞) (U : Set (Sp N)) (a : Sp N) (ξ : Mat m N) :
    ZU L ((· + a) ⁻¹' U) ξ ≤ ZU L U ξ := by
  refine le_iInf₂ fun φ hφ => (iInf₂_le _ (comp_add_mem_W1inf0 hφ a)).trans (le_of_eq ?_)
  have hmp := measurePreserving_add_right (volume : Measure (Sp N)) a
  have hemb : MeasurableEmbedding (fun y : Sp N => y + a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  simp_rw [fderiv_comp_add_right]
  exact hmp.setLIntegral_comp_preimage_emb hemb (fun y => L (ξ + fderiv ℝ φ y)) U

theorem ZU_preimage_add_eq (L : Mat m N → ℝ≥0∞) (U : Set (Sp N)) (a : Sp N) (ξ : Mat m N) :
    ZU L ((· + a) ⁻¹' U) ξ = ZU L U ξ := by
  refine le_antisymm (ZU_preimage_add L U a ξ) ?_
  have := ZU_preimage_add L ((· + a) ⁻¹' U) (-a) ξ
  rwa [← preimage_comp, show ((· + a) ∘ (· + -a) : Sp N → Sp N) = id from
    funext fun y => neg_add_cancel_right y a, preimage_id] at this

/-- `𝒵L(x,·) = ZU (L x) (cube 1 0)`. -/
theorem Zenv_eq_ZU (L : Sp N → Mat m N → ℝ≥0∞) (x : Sp N) (ξ : Mat m N) :
    Zenv L x ξ = ZU (L x) (cube 1 0) ξ := by
  have h : (Ycube : Set (Sp N)) = (· + -(fun _ => 1 / 2 : Sp N)) ⁻¹' cube 1 0 :=
    cube_eq_preimage_add 1 _
  change ZU (L x) Ycube ξ = _
  rw [h, ZU_preimage_add_eq]

/-! ### Proposition `FonsecaProperties`(d) on the unit cell -/

/-- A piecewise constant integral: if `g = c_l` on the disjoint open sets `V_l`, which cover `Q`
up to a null set, then `∫_Q g = ∑_l c_l |V_l|`. -/
theorem setLIntegral_pieces {n : ℕ} {Q : Set (Sp N)} {V : Fin n → Set (Sp N)}
    (hVo : ∀ l, IsOpen (V l)) (hVQ : ∀ l, V l ⊆ Q) (hVd : Pairwise fun i j => Disjoint (V i) (V j))
    (hVc : volume (Q \ ⋃ l, V l) = 0) (g : Sp N → ℝ≥0∞) (c : Fin n → ℝ≥0∞)
    (hg : ∀ l, ∀ y ∈ V l, g y = c l) :
    ∫⁻ y in Q, g y = ∑ l, c l * volume (V l) := by
  have hae : (Q : Set (Sp N)) =ᵐ[volume] ⋃ l, V l :=
    (ae_eq_set).2 ⟨hVc, by rw [sdiff_eq_empty.2 (iUnion_subset hVQ), measure_empty]⟩
  rw [setLIntegral_congr hae, lintegral_iUnion (fun l => (hVo l).measurableSet) hVd,
    tsum_fintype]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [setLIntegral_congr_fun (hVo l).measurableSet (hg l), setLIntegral_const]

/-- **Proposition `FonsecaProperties`(d)** on `Y = cube 1 0` with `φ ∈ Aff₀(Y)`:
`𝒵L(ξ) ≤ ∫_Y 𝒵L(ξ + ∇ψ)`. -/
theorem ZU_le_lintegral_Aff0 (L : Mat m N → ℝ≥0∞) (ξ : Mat m N) {ψ : Sp N → Tgt m}
    (hψ : ψ ∈ Aff0 (cube 1 (0 : Sp N))) :
    ZU L (cube 1 0) ξ ≤ ∫⁻ y in cube 1 0, ZU L (cube 1 0) (ξ + fderiv ℝ ψ y) := by
  classical
  set Q : Set (Sp N) := cube 1 0 with hQ
  set G := ZU L Q
  obtain ⟨K, n, V, ζ, hK, h0, hVo, hVQ, hVd, -, hVc, hψV⟩ := Aff0.data hψ
  have hRHS : ∫⁻ y in Q, G (ξ + fderiv ℝ ψ y) = ∑ l, G (ξ + ζ l) * volume (V l) :=
    setLIntegral_pieces hVo hVQ hVd hVc _ _ fun l y hy => by rw [(hψV l y hy).fderiv]
  rw [hRHS]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  -- finiteness of `G(ξ + ζ_l)` on the nonempty pieces
  have hfin : ∀ l, (V l).Nonempty → G (ξ + ζ l) < ⊤ := fun l hne => by
    have hpos : 0 < volume (V l) := (hVo l).measure_pos volume hne
    have hle : G (ξ + ζ l) * volume (V l) ≤ ∑ l, G (ξ + ζ l) * volume (V l) :=
      Finset.single_le_sum (f := fun l => G (ξ + ζ l) * volume (V l)) (fun _ _ => bot_le)
        (Finset.mem_univ l)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hpos.ne'] at hle
    exact (lt_top_iff_ne_top.1 hlt) (top_le_iff.1 hle)
  -- `ε`-optimal correctors
  have hopt : ∀ l, ∃ φ ∈ (W1inf0 Q : Set (Sp N → Tgt m)), (V l).Nonempty →
      ∫⁻ y in Q, L (ξ + ζ l + fderiv ℝ φ y) ≤ G (ξ + ζ l) + ε := fun l => by
    by_cases hne : (V l).Nonempty
    · have hlt' : G (ξ + ζ l) < G (ξ + ζ l) + ε :=
        ENNReal.lt_add_right (hfin l hne).ne (by simpa using hε.ne')
      obtain ⟨φ, h1⟩ := iInf_lt_iff.1 hlt'
      obtain ⟨hφ, hφlt⟩ := iInf_lt_iff.1 h1
      exact ⟨φ, hφ, fun _ => hφlt.le⟩
    · exact ⟨0, ⟨⟨0, LipschitzWith.const 0⟩, fun _ _ => rfl⟩, fun h => absurd h hne⟩
  choose φ hφW hφopt using hopt
  choose Kφ hKφ using fun l => (hφW l).1
  -- Vitali coverings of the pieces
  choose u huc hu hud hucov using fun l => exists_vitali_cells (hVo l) one_pos
  -- the glued corrector `Φ = ψ + ∑_k r_k φ_l((· - c_k)/r_k)`
  set ι := Σ l : Fin n, ↥(u l)
  have : ∀ l, Countable (u l) := fun l => (huc l).to_subtype
  have hιc : Countable ι := inferInstance
  set c : ι → Sp N := fun k => k.2.1.1
  set r : ι → ℝ := fun k => 2 * k.2.1.2
  set O : ι → Set (Sp N) := fun k => cube (r k) (c k)
  have hr : ∀ k, 0 < r k := fun k => by
    have := (hu k.1 k.2.1 k.2.2).1; simp only [r]; linarith
  have hOV : ∀ k, O k ⊆ V k.1 := fun k => (hu k.1 k.2.1 k.2.2).2.2
  have hOo : ∀ k, IsOpen (O k) := fun k => isOpen_cube _ _
  have hOd : Pairwise fun k k' => Disjoint (O k) (O k') := by
    rintro ⟨l, a⟩ ⟨l', a'⟩ hne
    by_cases hl : l = l'
    · subst hl
      have ha : (a : Sp N × ℝ) ≠ a' := fun h => hne (by rw [Subtype.coe_injective h])
      exact hud l a.2 a'.2 ha
    · exact (hVd hl).mono (hOV ⟨l, a⟩) (hOV ⟨l', a'⟩)
  set Km : ℝ≥0 := ∑ l, Kφ l
  set f : ι → Sp N → Tgt m := fun k => zcopy (φ k.1) (r k) (c k)
  have hf : ∀ k, LipschitzWith Km (f k) := fun k =>
    zcopy_lipschitz (hr k) _ ((hKφ k.1).weaken (Finset.single_le_sum (f := Kφ)
      (fun _ _ => bot_le) (Finset.mem_univ k.1)))
  have hf0 : ∀ k, ∀ y ∉ O k, f k y = 0 := fun k y hy =>
    zcopy_eq_zero (hr k) _ (hφW k.1).2 hy
  set F : Sp N → Tgt m := fun x => ∑' k, f k x
  have hFL : LipschitzWith Km F := lipschitzWith_tsum_cells hOo hOd hf hf0
  set Φ : Sp N → Tgt m := fun x => ψ x + F x
  have hΦ : Φ ∈ (W1inf0 Q : Set (Sp N → Tgt m)) := by
    refine ⟨⟨K + Km, hK.add hFL⟩, fun y hy => ?_⟩
    simp only [Φ, h0 y hy, zero_add]
    exact tsum_cells_of_notMem hf0 fun k hk => hy (hVQ _ (hOV k hk))
  -- the cubes cover `Q` up to a null set
  have hcovQ : volume (Q \ ⋃ k, O k) = 0 := by
    refine measure_mono_null (t := (Q \ ⋃ l, V l) ∪
      ⋃ l, (V l \ ⋃ a ∈ u l, cube (2 * a.2) a.1)) ?_
      (measure_union_null hVc (measure_iUnion_null hucov))
    rintro y ⟨hyQ, hyO⟩
    by_cases hyV : y ∈ ⋃ l, V l
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hyV
      refine Or.inr (mem_iUnion.2 ⟨l, hl, fun h => hyO ?_⟩)
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨⟨l, ⟨a, ha⟩⟩, hya⟩
    · exact Or.inl ⟨hyQ, hyV⟩
  have hOQ : ∀ k, O k ⊆ Q := fun k => (hOV k).trans (hVQ k.1)
  have haeQ : (Q : Set (Sp N)) =ᵐ[volume] ⋃ k, O k :=
    (ae_eq_set).2 ⟨hcovQ, by rw [sdiff_eq_empty.2 (iUnion_subset hOQ), measure_empty]⟩
  -- the energy on each cube
  have hcube : ∀ k, ∫⁻ y in O k, L (ξ + fderiv ℝ Φ y) ≤ volume (O k) * (G (ξ + ζ k.1) + ε) := by
    intro k
    have hdiff := hFL.ae_differentiableAt (μ := volume)
    have heq : ∫⁻ y in O k, L (ξ + fderiv ℝ Φ y) =
        ∫⁻ y in O k, L ((ξ + ζ k.1) + fderiv ℝ (f k) y) := by
      refine setLIntegral_congr_fun_ae (hOo k).measurableSet ?_
      filter_upwards [hdiff] with y hy hyO
      have hloc : F =ᶠ[𝓝 y] f k := by
        filter_upwards [(hOo k).mem_nhds hyO] with z hz using tsum_cells_of_mem hOd hf0 hz
      have hψd := hψV k.1 y (hOV k hyO)
      rw [show Φ = fun x => ψ x + F x from rfl, fderiv_fun_add hψd.differentiableAt hy,
        hψd.fderiv, hloc.fderiv_eq, add_assoc]
    rw [heq, lintegral_zcopy (hr k) (c k) L (φ k.1) (ξ + ζ k.1)]
    have hne : (V k.1).Nonempty := ⟨c k, hOV k (by
      simp only [O, cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
      intro i; constructor <;> linarith [hr k])⟩
    rw [show volume (O k) = ENNReal.ofReal (r k ^ N) by
      rw [volume_cube, ENNReal.ofReal_pow (hr k).le]]
    gcongr
    simpa only [add_assoc] using hφopt k.1 hne
  -- summing up
  have hsumV : ∀ l, ∑' a : u l, volume (O ⟨l, a⟩) = volume (V l) := fun l => by
    rw [← measure_biUnion (huc l) (hud l) (fun a _ => (isOpen_cube _ _).measurableSet)]
    exact measure_eq_measure_of_null_sdiff (iUnion₂_subset fun a ha => (hu l a ha).2.2) (hucov l)
  have hVtot : ∑ l, volume (V l) ≤ 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional (Fin n)),
      ← measure_iUnion hVd (fun l => (hVo l).measurableSet)]
    exact (measure_mono (iUnion_subset hVQ)).trans_eq volume_cube_one
  calc G ξ ≤ ∫⁻ y in Q, L (ξ + fderiv ℝ Φ y) := iInf₂_le Φ hΦ
    _ = ∑' k, ∫⁻ y in O k, L (ξ + fderiv ℝ Φ y) := by
        rw [setLIntegral_congr haeQ, lintegral_iUnion (fun k => (hOo k).measurableSet) hOd]
    _ ≤ ∑' k, volume (O k) * (G (ξ + ζ k.1) + ε) := ENNReal.tsum_le_tsum hcube
    _ = ∑ l, (G (ξ + ζ l) + ε) * volume (V l) := by
        rw [ENNReal.tsum_sigma', tsum_fintype]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [mul_comm (volume _)]
        rw [ENNReal.tsum_mul_left, hsumV]
    _ = ∑ l, G (ξ + ζ l) * volume (V l) + ε * ∑ l, volume (V l) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ l, G (ξ + ζ l) * volume (V l) + ε := by
        gcongr
        calc (ε : ℝ≥0∞) * ∑ l, volume (V l) ≤ ε * 1 := by gcongr
          _ = ε := mul_one _

/-- `𝒵_aff(𝒵L) = 𝒵L`. -/
theorem Zaff_ZU_eq (L : Mat m N → ℝ≥0∞) : Zaff (ZU L (cube 1 0)) = ZU L (cube 1 (0 : Sp N)) := by
  funext ξ
  refine le_antisymm ?_ (le_iInf₂ fun ψ hψ => ZU_le_lintegral_Aff0 L ξ hψ)
  refine (iInf₂_le (0 : Sp N → Tgt m) (zero_mem_Aff0 (isOpen_cube 1 0))).trans (le_of_eq ?_)
  have h0 : (fun y : Sp N => ZU L (cube 1 0) (ξ + fderiv ℝ (0 : Sp N → Tgt m) y)) =
      fun _ => ZU L (cube 1 0) ξ := by funext y; simp
  rw [h0, setLIntegral_const, volume_cube_one, mul_one]

/-- **Proposition `FonsecaProperties`(b)**: the cited result `CitedFonsecaRankOne` holds. -/
theorem citedFonsecaRankOne : CitedFonsecaRankOne N m := by
  intro L _ x hfin
  have hG : Zenv L x = ZU (L x) (cube 1 0) := funext (Zenv_eq_ZU L x)
  rw [hG] at hfin ⊢
  have h := Zaff_rankOneConvexOn (ZU (L x) (cube 1 (0 : Sp N)))
  rw [Zaff_ZU_eq] at h
  have hdom : interior (dom (ZU (L x) (cube 1 (0 : Sp N)))) = univ := by
    rw [show dom (ZU (L x) (cube 1 (0 : Sp N))) = univ from
      eq_univ_of_forall fun ξ => lt_top_iff_ne_top.2 (hfin ξ), interior_univ]
  rwa [hdom] at h

end StochHomog
