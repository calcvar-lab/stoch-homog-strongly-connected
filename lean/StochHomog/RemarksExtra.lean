import StochHomog.GammaLsc
import StochHomog.OepsOpen
import StochHomog.HypH0

/-!
# Remarks 2.10 (Γ-liminf), 3.9 (b) and 3.10 (`E(ω)` open)

* **Remark 2.10**, for the `Γ`-liminf (`GammaLiminfOe_le_liminf`): if `uₙ → u` in `Lᵖ(O)` then
  `Γ-liminf I_ε(u) ≤ liminf_n Γ-liminf I_ε(uₙ)`. (The `Γ`-limsup case is
  `GammaLimsupOe_le_liminf`, `GammaLsc.lean`.) The proof is a diagonal argument along a sequence
  `ε_k ↓ 0` at which the energies of the `k`-th family are small, completed by the families
  `v^{κ(ε)}` of `exists_diagonal_nhdsGT` elsewhere.
* **Remark 3.9 (b)** (`remark39_b`): under (H₀), `]0,1[ᴺ ∖ cl H(T_z ω)` is connected, being the
  image of the connected set `]0,1[ᴺ ∖ cl H₀(ω)` by the continuous map `(Φ^ω_z)⁻¹`.
* **Remark 3.10** (`isOpen_E`): `E(ω)` is open (locally finite union of closed holes).
-/

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Remark 2.10 for the `Γ`-liminf -/

theorem GammaLiminfOe_le_liminf {p : ℝ≥0∞} [Fact (1 ≤ p)] {O : Set (Sp N)}
    {Oe : ℝ → Set (Sp N)} (hsub : ∀ ε, Oe ε ⊆ O) (I : ∀ ε, W1p N m p (Oe ε) → ℝ≥0∞)
    (u : W1p N m p O) (us : ℕ → W1p N m p O)
    (hconv : Tendsto (fun n => eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O)) atTop
      (𝓝 0)) :
    GammaLiminfOe I u ≤ liminf (fun n => GammaLiminfOe I (us n)) atTop := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set L := liminf (fun n => GammaLiminfOe I (us n)) atTop
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  set η : ℕ → ℝ≥0∞ := fun k => ((k : ℝ≥0∞) + 1)⁻¹
  have hη0 : ∀ k, 0 < η k := fun k => ENNReal.inv_pos.2 (by simp)
  have hηanti : Antitone η := fun i j hij => by
    simp only [η]; gcongr
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k => ?_
    simp [η, Function.comp]
  -- choice of `n_k` and of the families `v^k`
  have hn : ∀ k, ∃ n, GammaLiminfOe I (us n) < L + η k ∧
      eLpNorm ((us n).toFun - u.toFun) p (volume.restrict O) < η k := by
    intro k
    have h1 := frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right hL (hη0 k).ne')
    have h2 := hconv.eventually (gt_mem_nhds (hη0 k))
    exact (h1.and_eventually h2).exists
  choose n hn using hn
  have hv : ∀ k, ∃ v : ∀ ε, W1p N m p (Oe ε), LpConv p Oe (fun ε => (v ε).toFun) (us (n k)).toFun ∧
      liminf (fun ε => I ε (v ε)) (𝓝[>] 0) < L + η k := by
    intro k
    obtain ⟨v, hv⟩ := iInf_lt_iff.1 (hn k).1
    obtain ⟨hvc, hvl⟩ := iInf_lt_iff.1 hv
    exact ⟨v, hvc, hvl⟩
  choose v hvc hvl using hv
  set Pk : ℕ → ℝ → Prop := fun k ε =>
    eLpNorm ((v k ε).toFun - (us (n k)).toFun) p (volume.restrict (Oe ε)) < η k
  set Qk : ℕ → ℝ → Prop := fun k ε => I ε (v k ε) < L + η k
  have hP : ∀ k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pk k ε := fun k => (hvc k).eventually (gt_mem_nhds (hη0 k))
  have hQ : ∀ k, ∃ᶠ ε in 𝓝[>] (0 : ℝ), Qk k ε := fun k =>
    frequently_lt_of_liminf_lt (by isBoundedDefault) (hvl k)
  -- points `ε ∈ ]0,δ[` where both hold
  have hpick : ∀ k (δ : ℝ), 0 < δ → ∃ e, e ∈ Ioo 0 δ ∧ Qk k e ∧ Pk k e := fun k δ hδ =>
    (((hQ k).and_eventually ((hP k).and (Ioo_mem_nhdsGT hδ))).exists).imp
      fun e he => ⟨he.2.2, he.1, he.2.1⟩
  choose pick hpick using hpick
  have hδpos : ∀ (k : ℕ) (e : {e : ℝ // 0 < e}), 0 < min e.1 (1 / ((k : ℝ) + 2)) :=
    fun k e => lt_min e.2 (by positivity)
  -- a strictly decreasing sequence `ε_k < 1/(k+1)`
  let εs : ℕ → {e : ℝ // 0 < e} := fun k => Nat.rec
    ⟨pick 0 1 one_pos, (hpick 0 1 one_pos).1.1⟩
    (fun k e => ⟨pick (k + 1) _ (hδpos k e), (hpick (k + 1) _ (hδpos k e)).1.1⟩) k
  have hεs0 : ∀ k, Qk k (εs k).1 ∧ Pk k (εs k).1 := by
    intro k
    cases k with
    | zero => exact (hpick 0 1 one_pos).2
    | succ k => exact (hpick (k + 1) _ (hδpos k (εs k))).2
  have hεsucc : ∀ k, (εs (k + 1)).1 < min (εs k).1 (1 / ((k : ℝ) + 2)) := fun k =>
    (hpick (k + 1) _ (hδpos k (εs k))).1.2
  have hεanti : StrictAnti fun k => (εs k).1 :=
    strictAnti_nat_of_succ_lt fun k => (hεsucc k).trans_le (min_le_left _ _)
  have hεpos : ∀ k, 0 < (εs k).1 := fun k => (εs k).2
  have hεsmall : ∀ k, (εs k).1 ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero =>
      have := (hpick 0 1 one_pos).1.2
      change pick 0 1 one_pos ≤ 1 / (((0 : ℕ) : ℝ) + 1)
      norm_num; exact this.le
    | succ k =>
      have := (hεsucc k).trans_le (min_le_right _ _)
      push_cast
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]; exact this.le
  have hεlim : Tendsto (fun k => (εs k).1) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hεpos⟩
    exact squeeze_zero (fun k => (hεpos k).le) hεsmall tendsto_one_div_add_atTop_nhds_zero_nat
  -- the diagonal family for the convergence
  obtain ⟨κ, hκ, hev⟩ := exists_diagonal_nhdsGT Pk hP
  -- the glued family: index `k` at `ε = ε_k`, `κ(ε)` elsewhere
  let jdx : ℝ → ℕ := fun ε => if h : ∃ k, (εs k).1 = ε then h.choose else κ ε
  have hjk : ∀ k, jdx (εs k).1 = k := by
    intro k
    have h : ∃ j, (εs j).1 = (εs k).1 := ⟨k, rfl⟩
    simp only [jdx, dif_pos h]
    exact hεanti.injective h.choose_spec
  have hjP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pk (jdx ε) ε := by
    filter_upwards [hev] with ε hε
    by_cases h : ∃ k, (εs k).1 = ε
    · obtain ⟨k, rfl⟩ := h
      rw [hjk]; exact (hεs0 k).2
    · simp only [jdx, dif_neg h]; exact hε
  have hjK : ∀ K, ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ≤ jdx ε := by
    intro K
    filter_upwards [hκ.eventually (eventually_ge_atTop K),
      Ioo_mem_nhdsGT (hεpos K)] with ε hε hεK
    by_cases h : ∃ k, (εs k).1 = ε
    · obtain ⟨k, rfl⟩ := h
      rw [hjk]
      by_contra hk
      push Not at hk
      exact absurd hεK.2 (not_lt.2 (hεanti.antitone hk.le))
    · simp only [jdx, dif_neg h]; exact hε
  set w : ∀ ε, W1p N m p (Oe ε) := fun ε => v (jdx ε) ε
  have hw : LpConv p Oe (fun ε => (w ε).toFun) u.toFun := by
    rw [LpConv, ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨K, hK⟩ := (hηlim.eventually (gt_mem_nhds (ENNReal.half_pos he.ne'))).exists_forall_of_atTop
    filter_upwards [hjP, hjK K] with ε hεP hεK
    have hmono : volume.restrict (Oe ε) ≤ volume.restrict O :=
      Measure.restrict_mono (hsub ε) le_rfl
    have hηj : η (jdx ε) < e / 2 := hK _ hεK
    calc eLpNorm ((w ε).toFun - u.toFun) p (volume.restrict (Oe ε))
        = eLpNorm (((v (jdx ε) ε).toFun - (us (n (jdx ε))).toFun) +
            ((us (n (jdx ε))).toFun - u.toFun)) p (volume.restrict (Oe ε)) := by
          congr 1; simp only [w]; abel
      _ ≤ eLpNorm ((v (jdx ε) ε).toFun - (us (n (jdx ε))).toFun) p (volume.restrict (Oe ε)) +
          eLpNorm ((us (n (jdx ε))).toFun - u.toFun) p (volume.restrict (Oe ε)) :=
          eLpNorm_add_le ((v (jdx ε) ε).memLp.1.sub
            ((us (n (jdx ε))).memLp.1.mono_measure hmono))
            (((us (n (jdx ε))).memLp.1.sub u.memLp.1).mono_measure hmono) hp1
      _ ≤ η (jdx ε) + η (jdx ε) := add_le_add hεP.le
          ((eLpNorm_mono_measure _ hmono).trans (hn (jdx ε)).2.le)
      _ ≤ e / 2 + e / 2 := add_le_add hηj.le hηj.le
      _ = e := ENNReal.add_halves e
  calc GammaLiminfOe I u ≤ liminf (fun ε => I ε (w ε)) (𝓝[>] 0) := iInf₂_le w hw
    _ ≤ liminf ((fun ε => I ε (w ε)) ∘ fun k => (εs k).1) atTop :=
        hεlim.liminf_le_liminf_comp
    _ ≤ liminf (fun k => L + η k) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
        simp only [Function.comp, w, hjk]
        exact (hεs0 k).1.le
    _ = L := by
        have : Tendsto (fun k => L + η k) atTop (𝓝 (L + 0)) := tendsto_const_nhds.add hηlim
        rw [add_zero] at this
        exact this.liminf_eq

/-! ### Remark 3.9 (b) -/

section R39b

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Remark 3.9 (b)**: under (H₀) at `ω`, `]0,1[ᴺ ∖ cl H(T_z ω)` is connected. -/
theorem remark39_b [NeZero N] (S : DynSystem P N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    {ω : Ω} (hH0 : HypH0 S H ω) (z : Fin N → ℤ) :
    IsConnected (cubeK 1 \ closure (H (S.T z ω))) := by
  obtain ⟨H₀, hH₀o, hH₀Y, -, hdisj, hconn, L, hL, hΦz⟩ := hH0
  obtain ⟨Φ, hbij, hfr, hA, hΦ⟩ := hΦz z
  set A := H (S.T z ω)
  set K := closure (cubeK (N := N) 1)
  have hAK : A ⊆ K := (hHY _).trans Ycell_subset_closure_cubeK
  obtain ⟨-, ha, -⟩ := remark39_core hH₀o hH₀Y hdisj hL hbij hfr hA hAK hΦ
  have hYo : IsOpen (cubeK (N := N) 1) := isOpen_cube _ _
  have hfrK : frontier (cubeK (N := N) 1) = K \ cubeK 1 := hYo.frontier_eq
  have hcont : ContinuousOn Φ K := by
    refine (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_ :
      LipschitzOnWith (Real.toNNReal L) Φ K).continuousOn
    rw [Real.coe_toNNReal _ (by linarith)]; exact (hΦ x hx y hy).2
  set Ψ := Function.invFunOn Φ K
  have hleft : LeftInvOn Ψ Φ K := hbij.injOn.leftInvOn_invFunOn
  have hright : RightInvOn Ψ Φ K := hbij.surjOn.rightInvOn_invFunOn
  have hΨK : MapsTo Ψ K K := fun w hw => hbij.surjOn.mapsTo_invFunOn hw
  have hΨc : ContinuousOn Ψ K := by
    refine (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_ :
      LipschitzOnWith (Real.toNNReal L) Ψ K).continuousOn
    rw [Real.coe_toNNReal _ (by linarith)]
    have h := (hΦ (Ψ x) (hΨK hx) (Ψ y) (hΨK hy)).1
    rwa [hright hx, hright hy] at h
  -- `Φ` maps `]0,1[ᴺ` into `]0,1[ᴺ` and `cl A` onto `cl H₀`
  have hint : ∀ x ∈ K, (x ∈ cubeK 1 ↔ Φ x ∈ cubeK 1) := by
    intro x hx
    constructor
    · intro hxY
      by_contra hΦx
      have hfΦ : Φ x ∈ frontier (cubeK (N := N) 1) := by
        rw [hfrK]; exact ⟨hbij.mapsTo hx, hΦx⟩
      rw [← hfr] at hfΦ
      obtain ⟨y, hy, hyx⟩ := hfΦ
      have hyK : y ∈ K := frontier_subset_closure hy
      rw [hbij.injOn hyK hx hyx] at hy
      rw [hfrK] at hy; exact hy.2 hxY
    · intro hΦx
      by_contra hxY
      have hxf : x ∈ frontier (cubeK (N := N) 1) := by rw [hfrK]; exact ⟨hx, hxY⟩
      have : Φ x ∈ frontier (cubeK (N := N) 1) := hfr ▸ mem_image_of_mem Φ hxf
      rw [hfrK] at this; exact this.2 hΦx
  have hclA : closure A ⊆ K := closure_minimal hAK isClosed_closure
  have himcl : Φ '' closure A = closure H₀ := by
    refine Subset.antisymm ?_ ?_
    · rw [← hA]; exact ContinuousOn.image_closure (s := A) (hcont.mono hclA)
    · have hcA : IsCompact (closure A) := by
        simpa [closure_closure] using ((isBounded_cube _ _).subset ha).isCompact_closure
      have hcpt : IsCompact (Φ '' closure A) := hcA.image_of_continuousOn (hcont.mono hclA)
      rw [← hA]
      exact closure_minimal (image_mono subset_closure) hcpt.isClosed
  have heq : cubeK 1 \ closure A = Ψ '' (cubeK 1 \ closure H₀) := by
    ext x
    constructor
    · rintro ⟨hxY, hxA⟩
      have hxK : x ∈ K := subset_closure hxY
      refine ⟨Φ x, ⟨(hint x hxK).1 hxY, fun hΦA => hxA ?_⟩, hleft hxK⟩
      rw [← himcl] at hΦA
      obtain ⟨y, hy, hyx⟩ := hΦA
      rwa [← hbij.injOn (hclA hy) hxK hyx]
    · rintro ⟨w, ⟨hwY, hwH⟩, rfl⟩
      have hwK : w ∈ K := subset_closure hwY
      have hΨw : Ψ w ∈ K := hΨK hwK
      refine ⟨(hint _ hΨw).2 (by rw [hright hwK]; exact hwY), fun hA' => hwH ?_⟩
      rw [← himcl, ← hright hwK]
      exact mem_image_of_mem Φ hA'
  rw [heq]
  exact hconn.image Ψ (hΨc.mono fun w hw => subset_closure hw.1)

end R39b

/-! ### Remark 3.10 -/

/-- **Remark 3.10**: `E(ω)` is open. -/
theorem isOpen_E {Ω : Type*} (A : ZAction Ω N) {H : Ω → Set (Sp N)} (hHY : ∀ ω, H ω ⊆ Ycell)
    (ω : Ω) : IsOpen (E A H ω) := by
  have heq : (⋃ z : Fin N → ℤ, (fun y => y + zcast z) '' closure (H (A.T z ω))) =
      ⋃ z, {x | z ∈ (univ : Set (Fin N → ℤ)) ∧ x ∈ hole A H ω 1 z} := by
    ext x
    simp only [mem_iUnion, mem_image, hole, inv_one, one_smul, mem_univ, true_and,
      mem_ofPred_eq]
    constructor
    · rintro ⟨z, y, hy, rfl⟩; exact ⟨z, by simpa using hy⟩
    · rintro ⟨z, hz⟩; exact ⟨z, x - zcast z, hz, by simp⟩
  rw [E, heq, isOpen_compl_iff]
  refine (locallyFinite_hole A hHY ω one_ne_zero univ).isClosed_iUnion fun z => ?_
  simpa using isClosed_hole A H ω 1 z

end StochHomog
