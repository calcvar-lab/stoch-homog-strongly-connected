import StochHomog.CellGlueExt
import StochHomog.LocalDirichlet

/-!
# Lemma 3.14 (`Lemma-Cell-Extension`): (H₀) implies (C₂)

Under (H₀) at `ω`, `(C₂^ω)` holds with `c = 1` and `C = L(ω)^{2+2N/p} C_{H₀(ω)}`.

Step 1 is `exists_cell_extension`, Step 2 `IsExtension.rescale`, Step 3 `exists_glued_extension`
and Step 4 (locality) is proved below. The cited results are `CitedCellExtension` (Theorem
`Extension-Theorem`) and `CitedBiLipComposition` (`Proof-Lemma-Cell-Extension-Change-Var`).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

universe u

variable {N m : ℕ}

/-! ### The open cells `ε(z + ]0,1[ᴺ)` -/

/-- The open cell `𝒞^ε_z = ε(z + ]0,1[ᴺ)`. -/
def openCell (ε : ℝ) (z : Fin N → ℤ) : Set (Sp N) :=
  (fun y => ε⁻¹ • y + -zcast z) ⁻¹' cubeK 1

theorem mem_cubeK_one {y : Sp N} : y ∈ cubeK 1 ↔ ∀ i, 0 < y i ∧ y i < 1 := by
  simp only [cubeK, cube, Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo]
  constructor <;> intro h i <;> obtain ⟨h1, h2⟩ := h i <;> constructor <;> linarith

theorem mem_openCell {ε : ℝ} (hε : 0 < ε) {z : Fin N → ℤ} {x : Sp N} :
    x ∈ openCell ε z ↔ ∀ i, ε * z i < x i ∧ x i < ε * (z i + 1) := by
  simp only [openCell, mem_preimage, mem_cubeK_one, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    zcast_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (z i : ℝ) < ε⁻¹ * x i := by linarith
      exact (lt_inv_mul_iff₀ hε).1 this
    · have : ε⁻¹ * x i < z i + 1 := by linarith
      exact (inv_mul_lt_iff₀ hε).1 this
  · rintro ⟨h1, h2⟩
    constructor
    · have := (lt_inv_mul_iff₀ hε).2 h1; linarith
    · have := (inv_mul_lt_iff₀ hε).2 h2; linarith

theorem isOpen_openCell (ε : ℝ) (z : Fin N → ℤ) : IsOpen (openCell ε z) :=
  (isOpen_cube _ _).preimage (by fun_prop)

theorem openCell_subset_cell {ε : ℝ} (hε : 0 < ε) (z : Fin N → ℤ) :
    openCell ε z ⊆ cell ε z := fun x hx i => by
  obtain ⟨h1, h2⟩ := (mem_openCell hε).1 hx i
  exact ⟨h1.le, h2⟩

theorem openCell_disjoint {ε : ℝ} (hε : 0 < ε) {z z' : Fin N → ℤ} (h : z ≠ z') :
    Disjoint (openCell ε z) (openCell ε z') := by
  refine Set.disjoint_left.2 fun x hx hx' => h (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := (mem_openCell hε).1 hx i
  obtain ⟨h1', h2'⟩ := (mem_openCell hε).1 hx' i
  have a : (z i : ℝ) < z' i + 1 := lt_of_mul_lt_mul_left (h1.trans h2') hε.le
  have b : (z' i : ℝ) < z i + 1 := lt_of_mul_lt_mul_left (h1'.trans h2) hε.le
  have a' : z i < z' i + 1 := by exact_mod_cast a
  have b' : z' i < z i + 1 := by exact_mod_cast b
  omega

theorem hole_eq (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) (ε : ℝ) (z : Fin N → ℤ) :
    hole A H ω ε z = (fun y => ε⁻¹ • y + -zcast z) ⁻¹' closure (H (A.T z ω)) := by
  ext x; simp [hole, sub_eq_add_neg]

theorem hole_subset_openCell (A : ZAction Ω N) {H : Ω → Set (Sp N)} {ω : Ω} {ε : ℝ}
    {z : Fin N → ℤ} (hcl : closure (H (A.T z ω)) ⊆ cubeK 1) :
    hole A H ω ε z ⊆ openCell ε z := by
  rw [hole_eq]; exact preimage_mono hcl

/-- An open cell meeting `Q_ρ(x₀)` is contained in `Q_{ρ+2ε}(x₀)` (its side is `ε`). -/
theorem openCell_subset_cube {ε : ℝ} (hε : 0 < ε) {z : Fin N → ℤ} {ρ : ℝ} {x₀ : Sp N}
    (h : ¬Disjoint (openCell ε z) (cube ρ x₀)) : openCell ε z ⊆ cube (ρ + 2 * ε) x₀ := by
  obtain ⟨q, hqC, hqQ⟩ := Set.not_disjoint_iff.1 h
  intro y hy
  simp only [cube, Set.mem_pi, Set.mem_univ, true_implies, mem_Ioo] at hqQ ⊢
  intro i
  obtain ⟨a1, a2⟩ := (mem_openCell hε).1 hqC i
  obtain ⟨b1, b2⟩ := (mem_openCell hε).1 hy i
  obtain ⟨c1, c2⟩ := hqQ i
  constructor <;> nlinarith

/-- `Z_ε` is finite when `O` is bounded. -/
theorem Zeps_finite {O : Set (Sp N)} (hOb : Bornology.IsBounded O) {ε : ℝ} (hε : 0 < ε) :
    (Zeps O ε).Finite := by
  obtain ⟨R, hR⟩ := hOb.subset_closedBall 0
  set M : ℤ := ⌈R / ε⌉
  refine (Set.Finite.pi (t := fun _ : Fin N => Icc (-M) M) fun _ => finite_Icc _ _).subset ?_
  intro z hz
  simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_Icc]
  intro i
  have hmem : ε • zcast z ∈ cell ε z := fun j => by
    simp only [Pi.smul_apply, zcast_apply, smul_eq_mul]
    exact ⟨le_rfl, by linarith⟩
  have hb := hR (hz hmem)
  rw [mem_closedBall, dist_zero_right] at hb
  have hi : |ε * z i| ≤ R := by
    have := norm_le_pi_norm (ε • zcast z) i
    simp only [Pi.smul_apply, zcast_apply, smul_eq_mul, Real.norm_eq_abs] at this
    linarith
  rw [abs_mul, abs_of_pos hε] at hi
  have hz' : |(z i : ℝ)| ≤ R / ε := by rw [le_div_iff₀ hε]; linarith
  have hzM : |(z i : ℝ)| ≤ M := hz'.trans (Int.le_ceil _)
  have : |z i| ≤ M := by exact_mod_cast hzM
  exact abs_le.1 this

/-! ### Lemma 3.14 -/

theorem Oeps_eq_biUnion {O : Set (Sp N)} (hOb : Bornology.IsBounded O) {ε : ℝ} (hε : 0 < ε)
    (A : ZAction Ω N) (H : Ω → Set (Sp N)) (ω : Ω) :
    Oeps O A H ω ε = O \ ⋃ z ∈ (Zeps_finite hOb hε).toFinset, hole A H ω ε z := by
  simp only [Oeps, Set.Finite.mem_toFinset]

set_option maxHeartbeats 1600000 in
/-- **Lemma 3.14** (`Lemma-Cell-Extension`), with the constants of the paper: if `H₀(ω)`, `L(ω)`
and the maps `Φ^ω_z` are as in (H₀) at `ω`, and `C_{H₀(ω)} ≥ 1` is a constant of an extension
operator `P_{H₀(ω)}` given by Theorem 3.13, then `(C₂^ω)` holds for `O_ε(ω)` with `c = 1` and
`C = L(ω)^{2+2N/p} C_{H₀(ω)}`. -/
theorem lemma313_explicit [NeZero N] {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hBL : CitedBiLipComposition N m p) (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hHY : ∀ ω, H ω ⊆ Ycell) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {ω : Ω} {H₀ : Set (Sp N)} (hH₀o : IsOpen H₀) (hH₀Y : H₀ ⊆ cubeK 1)
    (hH₀L : HasLipschitzBoundary H₀) (hdisj : Disjoint (closure H₀) (frontier (cubeK (N := N) 1)))
    (hconn : IsConnected (cubeK 1 \ closure H₀)) {L : ℝ} (hL : 1 ≤ L)
    (hΦz : ∀ z : Fin N → ℤ, ∃ Φ : Sp N → Sp N,
      BijOn Φ (closure (cubeK 1)) (closure (cubeK 1)) ∧
      Φ '' frontier (cubeK 1) = frontier (cubeK 1) ∧ Φ '' H (S.T z ω) = H₀ ∧
      BiLipOn Φ (closure (cubeK 1)) L)
    {CH : ℝ≥0} (hCH : 1 ≤ CH) {PH : W1p N m p (cubeK 1 \ closure H₀) → W1p N m p (cubeK 1)}
    (hPH : IsExtension CH PH) :
    HasLocalExtensionWith (m := m) p O (Oeps O S.toZAction H ω) (fun _ => sdiff_subset)
      (Real.toNNReal L ^ (2 + 2 * (N / p.toReal)) * CH) 1 := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hH0 : HypH0 S H ω := ⟨H₀, hH₀o, hH₀Y, hH₀L, hdisj, hconn, L, hL, hΦz⟩
  have hcl : ∀ z, closure (H (S.T z ω)) ⊆ cubeK 1 := fun z => (remark39 S hHY hH0 z).1
  set C : ℝ≥0 := Real.toNNReal L ^ (2 + 2 * (N / p.toReal)) * CH with hCdef
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (NNReal.one_le_rpow (by simpa using hL) (by positivity)) hCH
  -- Step 1
  have hcell : ∀ z, ∃ Pz : W1p N m p (cubeK 1 \ closure (H (S.T z ω))) → W1p N m p (cubeK 1),
      IsExtension C Pz := by
    intro z
    obtain ⟨Φ, hbij, hfr, hA, hΦ⟩ := hΦz z
    exact exists_cell_extension hBL hH₀o hH₀Y hdisj hL hbij hfr hA
      ((hHY _).trans Ycell_subset_closure_cubeK) hΦ hPH
  choose P1 hP1 using hcell
  intro ε hε
  -- Step 2
  have hres : ∀ z, ∃ Q' : W1p N m p
      ((fun y => ε⁻¹ • y + -zcast z) ⁻¹' (cubeK 1 \ closure (H (S.T z ω)))) →
      W1p N m p (openCell ε z), IsExtension C Q' := fun z =>
    (hP1 z).rescale hp (isOpen_cube _ _) ((isOpen_cube _ _).sdiff isClosed_closure)
      (inv_pos.2 hε) (-zcast z)
  choose Q' hQ' using hres
  have hdom : ∀ z, (fun y => ε⁻¹ • y + -zcast z) ⁻¹' (cubeK 1 \ closure (H (S.T z ω))) =
      openCell ε z \ hole S.toZAction H ω ε z := fun z => by
    rw [preimage_sdiff, hole_eq]; rfl
  -- Step 3
  set Z := (Zeps_finite hOb hε).toFinset with hZdef
  have hZ : ∀ z ∈ Z, cell ε z ⊆ O := fun z hz => (Set.Finite.mem_toFinset _).1 hz
  have hCO : ∀ z ∈ Z, openCell ε z ⊆ O := fun z hz => (openCell_subset_cell hε z).trans (hZ z hz)
  have hKC : ∀ z ∈ Z, hole S.toZAction H ω ε z ⊆ openCell ε z := fun z _ =>
    hole_subset_openCell _ (hcl z)
  have hKc : ∀ z ∈ Z, IsCompact (hole S.toZAction H ω ε z) := fun z hz => by
    refine (hOb.subset ((hKC z hz).trans (hCO z hz))).isCompact_closure.of_isClosed_subset ?_
      subset_closure
    rw [hole_eq]; exact isClosed_closure.preimage (by fun_prop)
  obtain ⟨P0, hP0, hP0loc, hP0R⟩ := exists_glued_extension hp hOo hOb Z
    (Cc := openCell ε) (K := hole S.toZAction H ω ε) (fun z _ => isOpen_openCell ε z) hCO hKc hKC
    (fun z _ z' _ h => openCell_disjoint hε h) hC1
    (fun z v => Q' z (W1p.cast (hdom z).symm v)) (fun z _ => (hQ' z).cast (hdom z))
  have hOε : Oeps O S.toZAction H ω ε = O \ ⋃ z ∈ Z, hole S.toZAction H ω ε z :=
    Oeps_eq_biUnion hOb hε S.toZAction H ω
  generalize hKalldef : (⋃ z ∈ Z, hole S.toZAction H ω ε z) = Kall at hOε P0
  have hKallc : IsCompact Kall := hKalldef ▸ Z.isCompact_biUnion hKc
  have hKallO : Kall ⊆ O := hKalldef ▸ iUnion₂_subset fun z hz => (hKC z hz).trans (hCO z hz)
  have hOεo : IsOpen (Oeps O S.toZAction H ω ε) := hOε ▸ hOo.sdiff hKallc.isClosed
  have hOεb : Bornology.IsBounded (Oeps O S.toZAction H ω ε) := hOb.subset sdiff_subset
  let Pe : W1p N m p (Oeps O S.toZAction H ω ε) → W1p N m p O := fun v => P0 (W1p.cast hOε v)
  have hPe : IsExtension C Pe := hP0.cast hOε.symm
  refine ⟨Pe, hPe, fun ρ x₀ hQO w hw => ?_⟩
  -- Step 4: locality with `c = 1`
  suffices key : ∀ v : W1p N m p (Oeps O S.toZAction H ω ε), v.toFun = w.1 → v.grad = w.2 →
      (O.indicator (Pe v).toFun, O.indicator (Pe v).grad) ∈ W1p0ae p (cube (ρ + 2 * 1 * ε) x₀) from
    key _ rfl rfl
  intro v hv1 hv2
  have hw0 : ∀ᵐ y, y ∉ cube ρ x₀ → w.1 y = 0 := hw.1
  have hfeq : ∀ᵐ y, y ∈ (Oeps O S.toZAction H ω ε) → (Pe v).toFun y = w.1 y := by
    rw [← hv1]; exact (ae_restrict_iff' hOεo.measurableSet).1 (hPe.eq_on v)
  have hgeq : ∀ᵐ y, y ∈ (Oeps O S.toZAction H ω ε) → (Pe v).grad y = w.2 y := by
    rw [← hv2]; exact (ae_restrict_iff' hOεo.measurableSet).1 (hPe.grad_ae_eq hOεo hOεb sdiff_subset v)
  have hw2 : ∀ᵐ y, y ∈ (closure (cube ρ x₀))ᶜ → w.2 y = 0 :=
    (ae_restrict_iff' isClosed_closure.isOpen_compl.measurableSet).1
      (W1p0ae.grad_ae_zero isClosed_closure.isOpen_compl
        (Set.disjoint_left.2 fun y hy hy' => hy (subset_closure hy')) hw)
  have hfr : ∀ᵐ y, y ∉ frontier (cube ρ x₀) :=
    measure_eq_zero_iff_ae_notMem.1 (volume_frontier_cube ρ x₀)
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · show MemLp (O.indicator (Pe v).toFun) p volume
    exact (memLp_indicator_iff_restrict (μ := volume) (p := p) (f := (Pe v).toFun)
      hOo.measurableSet).2 (Pe v).memLp
  · show MemLp (O.indicator (Pe v).grad) p volume
    exact (memLp_indicator_iff_restrict (μ := volume) (p := p) (f := (Pe v).grad)
      hOo.measurableSet).2 (Pe v).memLp_grad
  rotate_left
  · -- the support
    have hz : ∀ z ∈ Z, ∀ᵐ y, Disjoint (openCell ε z) (cube ρ x₀) → y ∈ openCell ε z → (Pe v).toFun y = 0 := by
      intro z hz
      by_cases hd : Disjoint (openCell ε z) (cube ρ x₀)
      · have h0 : (W1p.cast hOε v).toFun =ᵐ[volume.restrict
            (openCell ε z \ hole S.toZAction H ω ε z)] 0 := by
          rw [EventuallyEq, ae_restrict_iff'
            ((isOpen_openCell ε z).measurableSet.diff (hKc z hz).isClosed.measurableSet)]
          filter_upwards [hw0] with y hy hyC
          show v.toFun y = 0
          rw [hv1]; exact hy (fun hyQ => Set.disjoint_left.1 hd hyC.1 hyQ)
        have h1 := hP0loc _ z hz h0
        rw [EventuallyEq, ae_restrict_iff' (isOpen_openCell ε z).measurableSet] at h1
        filter_upwards [h1] with y hy _ hyC
        exact hy hyC
      · exact Eventually.of_forall fun y h => absurd h hd
    filter_upwards [hw0, (eventually_all_finset Z).2 hz] with y hy0 hyz hyout
    by_cases hyO : y ∈ O
    · rw [indicator_of_mem hyO]
      by_cases hC : ∃ z ∈ Z, y ∈ openCell ε z
      · obtain ⟨z, hzZ, hyC⟩ := hC
        refine hyz z hzZ ?_ hyC
        by_contra hd
        exact hyout (by simpa using openCell_subset_cube hε hd hyC)
      · push Not at hC
        change (P0 (W1p.cast hOε v)).toFun y = 0
        rw [hP0R _ y hyO hC]
        show v.toFun y = 0
        rw [hv1]; exact hy0 fun hyQ => hyout (cube_mono (by linarith) x₀ hyQ)
    · exact indicator_of_notMem hyO _
  · -- the weak gradient on `ℝᴺ`, by gluing `O` and `ℝᴺ ∖ ⋃ holes`
    obtain ⟨θ, hθ, hθc, hθO, hθ1⟩ := exists_bump_of_compact hKallc hOo hKallO
    have hL1 : MemLp (O.indicator (Pe v).toFun) p (volume.restrict univ) := by
      rw [Measure.restrict_univ]
      exact (memLp_indicator_iff_restrict (μ := volume) (p := p) (f := (Pe v).toFun)
      hOo.measurableSet).2 (Pe v).memLp
    have hL2 : MemLp (O.indicator (Pe v).grad) p (volume.restrict univ) := by
      rw [Measure.restrict_univ]
      exact (memLp_indicator_iff_restrict (μ := volume) (p := p) (f := (Pe v).grad)
      hOo.measurableSet).2 (Pe v).memLp_grad
    refine hasWeakGrad_glue ({()} : Finset Unit) (C := fun _ => O) (K := fun _ => Kall)
      (θ := fun _ => θ) (V := Kallᶜ) (fun _ _ => hθ) (fun _ _ => hθc) (fun _ _ => hθO)
      (fun _ _ => hθ1) (fun i _ j _ h => absurd (Subsingleton.elim i j) h)
      (fun _ _ => subset_univ O)
      (fun y hy => by simpa using hy.2) ?_ ?_
      (MemLp.integrableOn_compact hp1 hL1) (MemLp.integrableOn_compact hp1 hL2)
    · have hwK : HasWeakGrad Kallᶜ w.1 w.2 := HasWeakGrad.mono hw.2.2.2 (subset_univ _)
      refine HasWeakGrad.congr_ae_on hKallc.isClosed.isOpen_compl.measurableSet hwK ?_ ?_
      · rw [EventuallyEq, ae_restrict_iff' hKallc.isClosed.isOpen_compl.measurableSet]
        filter_upwards [hw0, hfeq] with y hy0 hyf hyK
        by_cases hyO : y ∈ O
        · rw [indicator_of_mem hyO, hyf (hOε ▸ ⟨hyO, hyK⟩)]
        · rw [indicator_of_notMem hyO, hy0 fun hyQ => hyO (hQO hyQ)]
      · rw [EventuallyEq, ae_restrict_iff' hKallc.isClosed.isOpen_compl.measurableSet]
        filter_upwards [hw2, hgeq, hfr] with y hy2 hyg hyfr hyK
        by_cases hyO : y ∈ O
        · rw [indicator_of_mem hyO, hyg (hOε ▸ ⟨hyO, hyK⟩)]
        · rw [indicator_of_notMem hyO]
          refine hy2 fun hycl => hyO (hQO ?_)
          by_contra hyQ
          exact hyfr ⟨hycl, by rwa [(isOpen_cube ρ x₀).interior_eq]⟩
    · intro _ _
      refine HasWeakGrad.congr_ae_on hOo.measurableSet (Pe v).weak ?_ ?_
      · rw [EventuallyEq, ae_restrict_iff' hOo.measurableSet]
        exact Eventually.of_forall fun y hy => (indicator_of_mem hy _).symm
      · rw [EventuallyEq, ae_restrict_iff' hOo.measurableSet]
        exact Eventually.of_forall fun y hy => (indicator_of_mem hy _).symm

/-- **Lemma 3.14** (`Lemma-Cell-Extension`): under (H₀) at `ω` (and `H(·) ⊆ [0,1[ᴺ`),
`(C₂^ω)` holds for `O_ε(ω)`, with `c = 1` and `C = L(ω)^{2+2N/p} C_{H₀(ω)}`
(`lemma313_explicit`). -/
theorem lemma313 [NeZero N] {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (hCE : CitedCellExtension N m p)
    (hBL : CitedBiLipComposition N m p) (S : DynSystem P N) {H : Ω → Set (Sp N)}
    (hHY : ∀ ω, H ω ⊆ Ycell) {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {ω : Ω} (hH0 : HypH0 S H ω) :
    HasLocalExtension (m := m) p O (Oeps O S.toZAction H ω) (fun _ => sdiff_subset) := by
  obtain ⟨H₀, hH₀o, hH₀Y, hH₀L, hdisj, hconn, L, hL, hΦz⟩ := hH0
  obtain ⟨CH, hCH, PH, hPH⟩ := hCE H₀ hH₀o hH₀Y hH₀L hdisj hconn
  have hC1 : 1 ≤ Real.toNNReal L ^ (2 + 2 * (N / p.toReal)) * CH := one_le_mul_of_one_le_of_one_le
    (NNReal.one_le_rpow (by simpa using hL) (by positivity)) hCH
  exact ⟨_, lt_of_lt_of_le one_pos hC1, 1, zero_le_one,
    lemma313_explicit hp hBL S hHY hOo hOb hH₀o hH₀Y hH₀L hdisj hconn hL hΦz hCH hPH⟩

/-- **Lemma 3.15** (`Lemma-Random-Grid`): under (H₀) (a.s.) and (H₁), (C₁) and (C₂) hold, with
`ϱ(ω) = 𝔼^𝓘[𝒮_E(]0,1[ᴺ)](ω) = 1 - 𝔼^𝓘[𝓛ᴺ(H(·))](ω)`; in particular, for `ℙ`-a.e. `ω`,
`{O_ε(ω)}` is `p`-strongly connected (Definition 2.6). -/
theorem lemma314 [NeZero N] {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    (hAK : CitedSubadditiveErgodic.{u} N) [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (hCE : CitedCellExtension N m p) (hBL : CitedBiLipComposition N m p)
    (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (hH0 : ∀ᵐ ω ∂P, HypH0 S H ω)
    (hH1 : MeasurableSet {q : Ω × Sp N | q.2 ∈ closure (H q.1)})
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O) :
    (∀ᵐ ω ∂P, HasDensity O (Oeps O S.toZAction H ω) ((P[SE S H (cubeK 1) | S.invSigma]) ω)) ∧
      (P[SE S H (cubeK 1) | S.invSigma] =ᵐ[P]
        fun ω => 1 - (P[fun ω => volume.real (H ω) | S.invSigma]) ω) ∧
      (∀ᵐ ω ∂P, HasLocalExtension (m := m) p O (Oeps O S.toZAction H ω)
        (fun _ => sdiff_subset)) ∧
      (∀ᵐ ω ∂P, IsStronglyConnected (m := m) p O (Oeps O S.toZAction H ω)
        (fun _ => sdiff_subset)) := by
  obtain ⟨hC1, hρ⟩ := lemma314_C1_of_H0 hAK S hHY hH0 hH1 hOo hOb
  have hC2 : ∀ᵐ ω ∂P, HasLocalExtension (m := m) p O (Oeps O S.toZAction H ω)
      (fun _ => sdiff_subset) :=
    hH0.mono fun ω h => lemma313 hp hCE hBL S hHY hOo hOb h
  exact ⟨hC1, hρ, hC2, (hC1.and hC2).mono fun ω h => ⟨⟨_, h.1⟩, h.2⟩⟩

end StochHomog
