import StochHomog.CellGluing

/-!
# Lemma 3.14, Step 1: extension in each cell

`P^ω_z(v) := P_{H₀}(v ∘ (Φ^ω_z)⁻¹) ∘ Φ^ω_z`, with constant `L^{2+2N/p} C_{H₀}`.
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-- The image of a null set by a Lipschitz map of `ℝᴺ` is null. -/
theorem volume_image_null_of_lipschitzOnWith {f : Sp N → Sp N} {K : ℝ≥0} {s t : Set (Sp N)}
    (hf : LipschitzOnWith K f s) (hts : t ⊆ s) (ht : volume t = 0) : volume (f '' t) = 0 := by
  have hd : (0 : ℝ) ≤ Fintype.card (Fin N) := by positivity
  have h1 := (hf.mono hts).hausdorffMeasure_image_le hd
  rw [← hausdorffMeasure_pi_real (ι := Fin N)] at ht ⊢
  exact le_antisymm (h1.trans (by rw [ht, mul_zero])) zero_le

theorem BiLipOn.mono {Φ : Sp N → Sp N} {K K' : Set (Sp N)} {L : ℝ} (h : BiLipOn Φ K L)
    (hK : K' ⊆ K) : BiLipOn Φ K' L := fun x hx y hy => h x (hK hx) y (hK hy)

theorem BiLipOn.lipschitzOnWith {Φ : Sp N → Sp N} {K : Set (Sp N)} {L : ℝ} (hL : 1 ≤ L)
    (h : BiLipOn Φ K L) : LipschitzOnWith (Real.toNNReal L) Φ K := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by linarith)]
  exact (h x hx y hy).2

section Geometry

variable [NeZero N] {Φ : Sp N → Sp N} {L : ℝ} {A H₀ : Set (Sp N)}

/-- The geometric facts on `Φ` used in Step 1 (Remark 3.9): with `Ψ = Φ⁻¹` on `[0,1]ᴺ`,
`Φ(]0,1[ᴺ ∖ cl A) = ]0,1[ᴺ ∖ cl H₀`, `Ψ(]0,1[ᴺ ∖ cl H₀) = ]0,1[ᴺ ∖ cl A`, `Φ(]0,1[ᴺ) = ]0,1[ᴺ`,
and `Ψ` is `L`-bi-Lipschitz, with `Ψ ∘ Φ = id` on `[0,1]ᴺ`. -/
theorem cell_geometry (hH₀o : IsOpen H₀) (hH₀Y : H₀ ⊆ cubeK 1)
    (hdisj : Disjoint (closure H₀) (frontier (cubeK (N := N) 1))) (hL : 1 ≤ L)
    (hbij : BijOn Φ (closure (cubeK 1)) (closure (cubeK 1)))
    (hfr : Φ '' frontier (cubeK 1) = frontier (cubeK 1)) (hA : Φ '' A = H₀)
    (hAK : A ⊆ closure (cubeK 1)) (hΦ : BiLipOn Φ (closure (cubeK 1)) L) :
    let Ψ := invFunOn Φ (closure (cubeK (N := N) 1))
    Φ '' (cubeK 1 \ closure A) = cubeK 1 \ closure H₀ ∧
    Ψ '' (cubeK 1 \ closure H₀) = cubeK 1 \ closure A ∧
    Φ '' cubeK 1 = cubeK 1 ∧ BiLipOn Ψ (closure (cubeK 1)) L ∧
    (∀ x ∈ closure (cubeK (N := N) 1), Ψ (Φ x) = x) := by
  intro Ψ
  set K := closure (cubeK (N := N) 1)
  have hYo : IsOpen (cubeK (N := N) 1) := isOpen_cube _ _
  have hfrK : frontier (cubeK (N := N) 1) = K \ cubeK 1 := hYo.frontier_eq
  have hcont : ContinuousOn Φ K := (hΦ.lipschitzOnWith hL).continuousOn
  have hKc : IsCompact K := (isBounded_cube _ _).isCompact_closure
  obtain ⟨-, ha, -⟩ := remark39_core hH₀o hH₀Y hdisj hL hbij hfr hA hAK hΦ
  have hleft : LeftInvOn Ψ Φ K := hbij.injOn.leftInvOn_invFunOn
  have hright : RightInvOn Ψ Φ K := hbij.surjOn.rightInvOn_invFunOn
  have hΨK : MapsTo Ψ K K := fun y hy => by
    have := hbij.surjOn hy
    exact invFunOn_mem this
  -- `Φ(cl A) = cl H₀`
  have hAcl : closure A ⊆ K := closure_minimal hAK isClosed_closure
  have himcl : Φ '' closure A = closure H₀ := by
    apply Subset.antisymm
    · rw [← hA]; exact (hcont.mono hAcl).image_closure
    · refine closure_minimal ?_ ((hKc.of_isClosed_subset isClosed_closure hAcl).image_of_continuousOn
        (hcont.mono hAcl)).isClosed
      rw [← hA]; exact image_mono subset_closure
  -- `Φ(]0,1[ᴺ) = ]0,1[ᴺ`
  have hcube : Φ '' cubeK 1 = cubeK 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hxK : x ∈ K := subset_closure hx
      by_contra h
      have h1 : Φ x ∈ frontier (cubeK (N := N) 1) := by
        rw [hfrK]; exact ⟨hbij.mapsTo hxK, h⟩
      rw [← hfr] at h1
      obtain ⟨x', hx', hxx'⟩ := h1
      have hx'K : x' ∈ K := frontier_subset_closure hx'
      rw [hbij.injOn hx'K hxK hxx'] at hx'
      rw [hfrK] at hx'; exact hx'.2 hx
    · intro y hy
      obtain ⟨x, hxK, rfl⟩ := hbij.surjOn (subset_closure hy)
      refine ⟨x, ?_, rfl⟩
      by_contra h
      have : x ∈ frontier (cubeK (N := N) 1) := by rw [hfrK]; exact ⟨hxK, h⟩
      have h1 : Φ x ∈ frontier (cubeK (N := N) 1) := hfr ▸ mem_image_of_mem Φ this
      rw [hfrK] at h1; exact h1.2 hy
  have hdiff : Φ '' (cubeK 1 \ closure A) = cubeK 1 \ closure H₀ := by
    rw [(hbij.injOn.mono subset_closure).image_sdiff, inter_eq_right.2 ha, hcube, himcl]
  have hΨdiff : Ψ '' (cubeK 1 \ closure H₀) = cubeK 1 \ closure A := by
    rw [← hdiff, (hleft.mono (sdiff_subset.trans subset_closure)).image_image]
  refine ⟨hdiff, hΨdiff, hcube, fun y hy y' hy' => ?_, fun x hx => hleft hx⟩
  have e1 := hright hy
  have e2 := hright hy'
  have h := hΦ (Ψ y) (hΨK hy) (Ψ y') (hΨK hy')
  rw [e1, e2] at h
  exact ⟨h.2, h.1⟩

end Geometry

theorem cell_const_bound {L : ℝ} (hL : 1 ≤ L) {a b e : ℝ} (he : a + b ≤ e) (he0 : 0 ≤ e)
    (CH : ℝ≥0) (X : ℝ≥0∞) :
    ENNReal.ofReal L ^ a * (CH * (ENNReal.ofReal L ^ b * X)) ≤
      ((Real.toNNReal L ^ e * CH : ℝ≥0) : ℝ≥0∞) * X := by
  set ℓ := ENNReal.ofReal L
  have hℓ : ((Real.toNNReal L : ℝ≥0) : ℝ≥0∞) = ℓ := rfl
  have hℓ1 : 1 ≤ ℓ := ENNReal.one_le_ofReal.2 hL
  have hℓ0 : ℓ ≠ 0 := (lt_of_lt_of_le one_pos hℓ1).ne'
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ he0, hℓ]
  calc ℓ ^ a * (CH * (ℓ ^ b * X)) = (ℓ ^ a * ℓ ^ b) * CH * X := by ring
    _ = ℓ ^ (a + b) * CH * X := by rw [ENNReal.rpow_add _ _ hℓ0 ENNReal.ofReal_ne_top]
    _ ≤ ℓ ^ e * CH * X := by
      gcongr

/-- **Lemma 3.14, Step 1** (`Proof-Lemma-Cell-Extension-Eq1`): if `Φ` maps the hole `A` of the
cell onto the reference hole `H₀` as in (H₀), then
`P(v) := P_{H₀}(v ∘ Φ⁻¹) ∘ Φ` is an extension operator from `W^{1,p}(]0,1[ᴺ ∖ cl A)` to
`W^{1,p}(]0,1[ᴺ)` with constant `L^{2+2N/p} C_{H₀}`. -/
theorem exists_cell_extension [NeZero N] {p : ℝ≥0∞} (hBL : CitedBiLipComposition N m p)
    {H₀ A : Set (Sp N)} (hH₀o : IsOpen H₀) (hH₀Y : H₀ ⊆ cubeK 1)
    (hdisj : Disjoint (closure H₀) (frontier (cubeK (N := N) 1))) {L : ℝ} (hL : 1 ≤ L)
    {Φ : Sp N → Sp N} (hbij : BijOn Φ (closure (cubeK 1)) (closure (cubeK 1)))
    (hfr : Φ '' frontier (cubeK 1) = frontier (cubeK 1)) (hA : Φ '' A = H₀)
    (hAK : A ⊆ closure (cubeK 1)) (hΦ : BiLipOn Φ (closure (cubeK 1)) L)
    {CH : ℝ≥0} {PH : W1p N m p (cubeK 1 \ closure H₀) → W1p N m p (cubeK 1)}
    (hPH : IsExtension CH PH) :
    ∃ P : W1p N m p (cubeK 1 \ closure A) → W1p N m p (cubeK 1),
      IsExtension (Real.toNNReal L ^ (2 + 2 * (N / p.toReal)) * CH) P := by
  obtain ⟨hdiff, hΨdiff, hcube, hΨ, hΨΦ⟩ :=
    cell_geometry hH₀o hH₀Y hdisj hL hbij hfr hA hAK hΦ
  set Ψ := invFunOn Φ (closure (cubeK (N := N) 1))
  have hYo : IsOpen (cubeK (N := N) 1) := isOpen_cube _ _
  have hY0o : IsOpen (cubeK (N := N) 1 \ closure H₀) := hYo.sdiff isClosed_closure
  have hYAo : IsOpen (cubeK (N := N) 1 \ closure A) := hYo.sdiff isClosed_closure
  have hBΨ := hBL _ _ Ψ L hY0o hYAo hL (hΨ.mono (sdiff_subset.trans subset_closure)) hΨdiff
  have hBΦ := hBL _ _ Φ L hYo hYo hL (hΦ.mono subset_closure) hcube
  choose w1 hw1eq hw1n hw1g using hBΨ
  choose w3 hw3eq hw3n hw3g using hBΦ
  have ha0 : (0 : ℝ) ≤ N / p.toReal := by positivity
  refine ⟨fun v => w3 (PH (w1 v)), ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩⟩
  · -- `P(v) = v` a.e. on `]0,1[ᴺ ∖ cl A`
    have h1 := hPH.eq_on (w1 v)
    rw [EventuallyEq, ae_restrict_iff' hY0o.measurableSet, ae_iff] at h1
    rw [EventuallyEq, ae_restrict_iff' hYAo.measurableSet, ae_iff]
    set B := {y | ¬(y ∈ cubeK 1 \ closure H₀ → (PH (w1 v)).toFun y = (w1 v).toFun y)}
    have hBK : B ⊆ closure (cubeK 1) := fun y hy => by
      simp only [B, mem_ofPred_eq, Classical.not_imp] at hy
      exact subset_closure hy.1.1
    refine measure_mono_null ?_ (volume_image_null_of_lipschitzOnWith
      (hΨ.lipschitzOnWith hL) hBK h1)
    intro x hx
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    obtain ⟨hxA, hne⟩ := hx
    have hxK : x ∈ closure (cubeK (N := N) 1) := subset_closure hxA.1
    have hΦx : Φ x ∈ cubeK 1 \ closure H₀ := hdiff ▸ mem_image_of_mem Φ hxA
    refine ⟨Φ x, ?_, hΨΦ x hxK⟩
    simp only [B, mem_ofPred_eq, Classical.not_imp]
    refine ⟨hΦx, fun heq => hne ?_⟩
    rw [hw3eq _ x hxA.1, heq, hw1eq v _ hΦx, hΨΦ x hxK]
  · calc eLpNorm (w3 (PH (w1 v))).toFun p (volume.restrict (cubeK 1))
        ≤ ENNReal.ofReal L ^ (N / p.toReal) *
            eLpNorm (PH (w1 v)).toFun p (volume.restrict (cubeK 1)) := hw3n _
      _ ≤ ENNReal.ofReal L ^ (N / p.toReal) * (CH * (ENNReal.ofReal L ^ (N / p.toReal) *
            eLpNorm v.toFun p (volume.restrict (cubeK 1 \ closure A)))) := by
          gcongr
          exact (hPH.bound _).trans (by gcongr; exact hw1n v)
      _ ≤ _ := cell_const_bound hL (by linarith) (by positivity) CH _
  · calc eLpNorm (w3 (PH (w1 v))).grad p (volume.restrict (cubeK 1))
        ≤ ENNReal.ofReal L ^ (1 + N / p.toReal) *
            eLpNorm (PH (w1 v)).grad p (volume.restrict (cubeK 1)) := hw3g _
      _ ≤ ENNReal.ofReal L ^ (1 + N / p.toReal) * (CH * (ENNReal.ofReal L ^ (1 + N / p.toReal) *
            eLpNorm v.grad p (volume.restrict (cubeK 1 \ closure A)))) := by
          gcongr
          exact (hPH.bound_grad _).trans (by gcongr; exact hw1g v)
      _ ≤ _ := cell_const_bound hL (by linarith) (by positivity) CH _

end StochHomog
