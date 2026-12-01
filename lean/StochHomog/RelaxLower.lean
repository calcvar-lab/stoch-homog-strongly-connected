import StochHomog.ZenvQc
import StochHomog.LpDiff
import Homogenization.MeasureLimit

/-!
# Lower bound in the relaxation of singular integrals

Second part of the proof of Theorem `Appendix-Singular-relax-Theorem` (`CitedSingularRelaxation`):
under (R₁), (R₂) and (R₃) the functional `v ↦ ∫_D 𝒵L(x,∇v)` is sequentially lower semicontinuous
for the `Lᵖ(D)`-convergence of `W^{1,p}(D;ℝᵐ)`, hence
`∫_D 𝒵L(x,∇u) ≤ lscEnv (v ↦ ∫_D L(x,∇v)) u`.

The proof is the blow-up method (Fonseca–Müller):
* the energy measures `𝒵L(x,∇vₙ) dx` converge (up to a subsequence) to a finite measure `μ`
  (`citedMeasureLimit_holds`);
* at a.e. `x₀ ∈ D`: `μ` has a finite density along cubes, `u` is `Lᵖ`-differentiable
  (`citedLpDifferentiability`) and `λ` is continuous at `x₀` (`ae_continuousAt_of_inClassLambda`,
  a consequence of property (P) of the class `Λ`);
* with a cut-off between `Q_{sρ}(x₀)` and `Q_ρ(x₀)` and the quasiconvexity of `𝒵L(x₀,·)` in
  `W^{1,p}_0(Q_ρ(x₀))` (`Zenv_mul_le_W1p0_cube`), (R₃) (`Zenv_le_of_lambda`) and the coercivity
  (R₁) for the layer, `𝒵L(x₀,∇u(x₀)) ≤ dμ/dx(x₀)`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Translation of the quasiconvexity inequality -/

theorem preimage_add_cube (ρ : ℝ) (c : Sp N) : (· + c) ⁻¹' cube ρ c = cube ρ 0 := by
  ext y
  simp only [mem_preimage, cube, Set.mem_pi, mem_univ, mem_Ioo, Pi.add_apply,
    Pi.zero_apply, zero_sub, zero_add, forall_const]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

variable {p : ℝ≥0∞} {L : Sp N → Mat m N → ℝ≥0∞} {β : ℝ}

/-- `𝒵L(x,·)` is quasiconvex for the test functions of `W^{1,p}_0(Q_ρ(c))`, for every centre `c`
(translation of `Zenv_mul_le_W1p0`). -/
theorem Zenv_mul_le_W1p0_cube (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hLm : Measurable (uncurry L))
    (hβ : 0 ≤ β) (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal)) (x : Sp N)
    {ρ : ℝ} (hρ : 0 < ρ) (c : Sp N) (ξ : Mat m N) {u : (Sp N → Tgt m) × (Sp N → Mat m N)}
    (hu : u ∈ W1p0 p (cube ρ c)) :
    Zenv L x ξ * volume (cube ρ c) ≤ ∫⁻ y in cube ρ c, Zenv L x (ξ + u.2 y) := by
  have hmp : MeasurePreserving (· + c) (volume : Measure (Sp N)) volume :=
    measurePreserving_add_right volume c
  set u' : (Sp N → Tgt m) × (Sp N → Mat m N) := (fun y => u.1 (y + c), fun y => u.2 (y + c))
  have hu' : u' ∈ W1p0 p (cube ρ 0) := by
    refine ⟨fun y hy => hu.1 _ ?_, hu.2.1.comp_measurePreserving hmp,
      hu.2.2.1.comp_measurePreserving hmp, ?_⟩
    · rw [← preimage_add_cube ρ c] at hy; exact hy
    · have h := hu.2.2.2.comp_add_set c
      simpa using h
  have h := Zenv_mul_le_W1p0 hp1 hp hLm hβ hR2 x hρ ξ hu'
  have hvol : volume (cube ρ c) = volume (cube ρ (0 : Sp N)) := by
    rw [volume_cube, volume_cube]
  have hint : ∫⁻ y in cube ρ c, Zenv L x (ξ + u.2 y) =
      ∫⁻ y in cube ρ 0, Zenv L x (ξ + u.2 (y + c)) := by
    rw [← preimage_add_cube ρ c]
    exact (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c)
      (fun y => Zenv L x (ξ + u.2 y)) _).symm
  rw [hvol, hint]
  exact h

/-! ### Property (P) implies the a.e. continuity of `λ` -/

/-- A function `λ` of the class `Λ` is continuous at almost every point: by property (P), each
cube `Q` contains compacts `K_δ` with `𝓛ᴺ(∂K_δ) = 0`, `𝓛ᴺ(Q̄ ∖ K_δ) < δ` and `λ|_{K_δ}`
continuous, and `λ` is continuous at every interior point of `K_δ`. -/
theorem ae_continuousAt_of_inClassLambda {lam : Sp N → ℝ} (h : InClassLambda lam) :
    ∀ᵐ x ∂volume, ContinuousAt lam x := by
  obtain ⟨-, -, δ₀, hδ₀, hP⟩ := h
  have key : ∀ R : ℕ, ∀ᵐ x ∂volume, x ∈ cube ((R : ℝ) + 1) (0 : Sp N) → ContinuousAt lam x := by
    intro R
    set U := cube ((R : ℝ) + 1) (0 : Sp N)
    have hK : ∀ k : ℕ, ∃ K : Set (Sp N), IsCompact K ∧ K ⊆ closure U ∧
        volume (frontier K) = 0 ∧ volume (closure U \ K) < ENNReal.ofReal (δ₀ / (k + 1)) ∧
        ContinuousOn lam K := fun k =>
      hP U (isOpen_cube _ _) (isBounded_cube _ _) (volume_frontier_cube _ _) _
        ⟨by positivity, div_le_self hδ₀.le (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)⟩
    choose K _ _ hKf hKm hKc using hK
    set S := ⋃ k, interior (K k)
    have hbad : volume (U \ S) = 0 := by
      have hle : ∀ k : ℕ, volume (U \ S) ≤ ENNReal.ofReal (δ₀ / (k + 1)) := by
        intro k
        have hsub : U \ S ⊆ (closure U \ K k) ∪ frontier (K k) := by
          rintro y ⟨hyU, hyS⟩
          have hyi : y ∉ interior (K k) := fun hy => hyS (mem_iUnion.2 ⟨k, hy⟩)
          by_cases hyK : y ∈ K k
          · exact Or.inr ⟨subset_closure hyK, hyi⟩
          · exact Or.inl ⟨subset_closure hyU, hyK⟩
        calc volume (U \ S) ≤ volume ((closure U \ K k) ∪ frontier (K k)) := measure_mono hsub
          _ ≤ volume (closure U \ K k) + volume (frontier (K k)) := measure_union_le _ _
          _ ≤ ENNReal.ofReal (δ₀ / (k + 1)) := by rw [hKf k, add_zero]; exact (hKm k).le
      have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (δ₀ / (k + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        simpa using tendsto_const_div_atTop_nhds_zero_nat δ₀ |>.comp (tendsto_add_atTop_nat 1)
          |>.congr (fun k => by simp)
      exact le_antisymm (ge_of_tendsto' ht hle) zero_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with x hx hxU
    have hxS : x ∈ S := by
      by_contra hxS; exact hx ⟨hxU, hxS⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxS
    exact (hKc k).continuousAt (mem_interior_iff_mem_nhds.1 hk)
  filter_upwards [ae_all_iff.2 key] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * ‖x‖)
  refine hx R ?_
  rw [cube_eq_ball (by positivity), mem_ball, dist_zero_right]
  linarith

/-! ### The cut-off estimate at a fixed scale -/

theorem enorm_rpow_le_inv_mul {α : ℝ} (hα : 0 < α) {q : ℝ} {L : Sp N → Mat m N → ℝ≥0∞}
    (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ q ≤ Zenv L x ξ) (y : Sp N) (ξ : Mat m N) :
    ‖ξ‖ₑ ^ q ≤ (ENNReal.ofReal α)⁻¹ * Zenv L y ξ := by
  have hα0 : ENNReal.ofReal α ≠ 0 := by simpa using hα
  calc ‖ξ‖ₑ ^ q = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * ‖ξ‖ₑ ^ q) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hα0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr; exact hR1 y ξ

/-- **The cut-off estimate.** With the cut-off `φ` between `Q_{sρ}(x₀)` and `Q_ρ(x₀)`, the
competitor `ℓ + φ(v - ℓ)` (`ℓ(y) = a + A(y - x₀)`) and the quasiconvexity of `𝒵L(x₀,·)` give
`𝒵L(x₀,A)|Q_ρ| ≤ η|Q_ρ| + (1+η)∫_{Q_ρ} 𝒵L(y,∇v) + β̃ (|Q_ρ ∖ Q_{sρ}| + Kᵖ ∫_{Q_ρ} ρ^{-p}|v-ℓ|ᵖ
+ α⁻¹ ∫_{Q_ρ ∖ Q_{sρ}} 𝒵L(y,∇v))`, when `|λ(x₀) - λ| ≤ η` on `Q_ρ(x₀)`. -/
theorem blowup_step [Fact (1 ≤ p)] (hp : p ≠ ⊤) {D : Set (Sp N)} (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hLm : Measurable (uncurry L)) {α : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ Zenv L x ξ)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {lam : Sp N → ℝ} (hR3 : LambdaContinuity L lam)
    (v : W1p N m p D) (a : Tgt m) (A : Mat m N) (x₀ : Sp N) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hcl : closedBall x₀ (ρ / 2) ⊆ D) {η : ℝ}
    (hlam : ∀ y ∈ cube ρ x₀, |lam x₀ - lam y| ≤ η) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, ‖fderiv ℝ (cutoff hs ρ x₀) y‖ ≤ K / ρ) :
    Zenv L x₀ A * volume (cube ρ x₀) ≤
      ENNReal.ofReal η * volume (cube ρ x₀) +
        (1 + ENNReal.ofReal η) * (∫⁻ y in cube ρ x₀, Zenv L y (v.grad y)) +
      ENNReal.ofReal (betaTilde p.toReal β A) * (volume (cube ρ x₀ \ cube (s * ρ) x₀) +
        ENNReal.ofReal (K ^ p.toReal) * (∫⁻ y in cube ρ x₀,
          ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖v.toFun y - affX a A x₀ y‖ₑ ^ p.toReal) +
        (ENNReal.ofReal α)⁻¹ * ∫⁻ y in cube ρ x₀ \ cube (s * ρ) x₀, Zenv L y (v.grad y)) := by
  have hχ : ((fun y => cutoff hs ρ x₀ y • (v.toFun y - affineMap a A x₀ y)),
      (fun y => cutoff hs ρ x₀ y • (v.grad y - A) +
        (fderiv ℝ (cutoff hs ρ x₀) y).smulRight (v.toFun y - affineMap a A x₀ y))) ∈
      W1p0 p (cube ρ x₀) := by
    obtain ⟨q', rfl⟩ : ∃ q' : ℝ, p = ENNReal.ofReal q' :=
      ⟨p.toReal, (ENNReal.ofReal_toReal hp).symm⟩
    exact cutoff_sub_affine_mem_W1p0 hDo hDb v a A x₀ hs hρ x₀ hcl
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hq : 1 ≤ p.toReal := one_le_toReal_of_fact hp
  have hqc := Zenv_mul_le_W1p0_cube hp1 hp hLm hβ hR2 x₀ hρ x₀ A hχ
  refine hqc.trans ?_
  simp only
  set c := cutoff hs ρ x₀ with hc
  set Q := cube ρ x₀ with hQ
  set Qs := cube (s * ρ) x₀ with hQs_def
  have hQs : Qs ⊆ Q := cube_mono (mul_le_of_le_one_left hρ.le hs.2.le) x₀
  have hQD : Q ⊆ D := by
    rw [hQ, cube_eq_ball hρ]; exact ball_subset_closedBall.trans hcl
  have hmL : MeasurableSet (Q \ Qs) :=
    (isOpen_cube _ _).measurableSet.diff (isOpen_cube _ _).measurableSet
  have hU : ∀ F : Sp N → ℝ≥0∞, ∫⁻ y in Q, F y = (∫⁻ y in Qs, F y) + ∫⁻ y in Q \ Qs, F y := by
    intro F
    have h := lintegral_union (μ := volume) (f := F) hmL (disjoint_sdiff_right (s := Qs) (t := Q))
    rw [union_sdiff_cancel hQs] at h
    convert h using 1
  refine le_trans (le_of_eq (hU _)) ?_
  refine add_le_add ?_ ?_
  · -- the inner cube: `∇(ℓ + φ(v-ℓ)) = ∇v`, and (R₃)
    calc ∫⁻ y in Qs, Zenv L x₀ (A + (c y • (v.grad y - A) +
            (fderiv ℝ c y).smulRight (v.toFun y - affineMap a A x₀ y)))
        = ∫⁻ y in Qs, Zenv L x₀ (v.grad y) := by
          refine setLIntegral_congr_fun (isOpen_cube _ _).measurableSet fun y hy => ?_
          have h1 : c y = 1 := cutoff_eq_one hs hρ x₀ hy
          have h0 : fderiv ℝ c y = 0 := fderiv_cutoff_eq_zero hs hρ x₀ hy
          rw [h1, h0, one_smul, ContinuousLinearMap.zero_smulRight, add_zero]
          congr 1; abel
      _ ≤ ∫⁻ y in Qs, (ENNReal.ofReal η + (1 + ENNReal.ofReal η) * Zenv L y (v.grad y)) := by
          refine setLIntegral_mono' (isOpen_cube _ _).measurableSet fun y hy => ?_
          refine (Zenv_le_of_lambda hLm hR3 x₀ y (v.grad y)).trans ?_
          have h := ENNReal.ofReal_le_ofReal (hlam y (hQs hy))
          gcongr
      _ ≤ ∫⁻ y in Q, (ENNReal.ofReal η + (1 + ENNReal.ofReal η) * Zenv L y (v.grad y)) :=
          lintegral_mono_set hQs
      _ = ENNReal.ofReal η * volume Q + (1 + ENNReal.ofReal η) * ∫⁻ y in Q, Zenv L y (v.grad y) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (by finiteness)]
  · -- the layer: growth (R₂), the cut-off bound and the coercivity (R₁)
    set X : Sp N → ℝ≥0∞ := fun y => ENNReal.ofReal (K ^ p.toReal) *
      (ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖v.toFun y - affX a A x₀ y‖ₑ ^ p.toReal) with hX
    have hXm : AEMeasurable X (volume.restrict D) := by
      have h1 : AEMeasurable (fun y => v.toFun y - affX a A x₀ y) (volume.restrict D) :=
        v.memLp.1.aemeasurable.sub (lipschitzWith_affineMap a A x₀).continuous.aemeasurable
      exact ((h1.enorm.pow_const _).const_mul _).const_mul _
    have hXm' : AEMeasurable (fun y => 1 + X y) (volume.restrict (Q \ Qs)) :=
      (aemeasurable_const.add hXm).mono_measure
        (Measure.restrict_mono (sdiff_subset.trans hQD) le_rfl)
    calc ∫⁻ y in Q \ Qs, Zenv L x₀ (A + (c y • (v.grad y - A) +
            (fderiv ℝ c y).smulRight (v.toFun y - affineMap a A x₀ y)))
        ≤ ∫⁻ y in Q \ Qs, ENNReal.ofReal (betaTilde p.toReal β A) *
            (1 + X y + ‖v.grad y‖ₑ ^ p.toReal) := by
          refine lintegral_mono fun y => (hR2 x₀ _).trans ?_
          exact enorm_rpow_bound hq hβ A (v.grad y) (c y) (cutoff_nonneg hs ρ x₀ y)
            (cutoff_le_one hs ρ x₀ y) (fderiv ℝ c y) _ hK0 hρ (hK y)
      _ ≤ ∫⁻ y in Q \ Qs, ENNReal.ofReal (betaTilde p.toReal β A) *
            (1 + X y + (ENNReal.ofReal α)⁻¹ * Zenv L y (v.grad y)) := by
          refine lintegral_mono fun y => ?_
          gcongr
          exact enorm_rpow_le_inv_mul hα hR1 y _
      _ = ENNReal.ofReal (betaTilde p.toReal β A) * (volume (Q \ Qs) + (∫⁻ y in Q \ Qs, X y) +
            (ENNReal.ofReal α)⁻¹ * ∫⁻ y in Q \ Qs, Zenv L y (v.grad y)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hXm',
            lintegral_add_left measurable_const, setLIntegral_const, one_mul,
            lintegral_const_mul' (ENNReal.ofReal α)⁻¹ _ (by finiteness)]
      _ ≤ _ := by
          gcongr
          calc ∫⁻ y in Q \ Qs, X y ≤ ∫⁻ y in Q, X y := lintegral_mono_set sdiff_subset
            _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ### Passing to the limit -/

theorem limsup_add_le_ennreal (X Y : ℕ → ℝ≥0∞) :
    limsup (fun n => X n + Y n) atTop ≤ limsup X atTop + limsup Y atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hX : limsup X atTop ≠ ⊤ := (ENNReal.add_lt_top.1 hlt).1.ne
  have hY : limsup Y atTop ≠ ⊤ := (ENNReal.add_lt_top.1 hlt).2.ne
  have he : (0 : ℝ≥0∞) < (ε / 2 : ℝ≥0) := by simpa using hε.ne'
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (ENNReal.lt_add_right hX he.ne'),
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hY he.ne')] with n h1 h2
  calc X n + Y n ≤ (limsup X atTop + (ε / 2 : ℝ≥0)) + (limsup Y atTop + (ε / 2 : ℝ≥0)) :=
        add_le_add h1.le h2.le
    _ = limsup X atTop + limsup Y atTop + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

theorem limsup_aff_le {a b c d e g : ℝ≥0∞} (hb : b ≠ ⊤) (hc : c ≠ ⊤) (he : e ≠ ⊤)
    (hg : g ≠ ⊤) {G E H : ℕ → ℝ≥0∞} {G' E' H' : ℝ≥0∞} (hG : limsup G atTop ≤ G')
    (hE : limsup E atTop ≤ E') (hH : limsup H atTop ≤ H') :
    limsup (fun n => a + b * G n + c * (d + e * E n + g * H n)) atTop ≤
      a + b * G' + c * (d + e * E' + g * H') := by
  have hadd : ∀ X Y : ℕ → ℝ≥0∞, limsup (fun n => X n + Y n) atTop ≤
      limsup X atTop + limsup Y atTop := limsup_add_le_ennreal
  have hcst : ∀ (k : ℝ≥0∞) (X : ℕ → ℝ≥0∞), limsup (fun n => k + X n) atTop ≤
      k + limsup X atTop := fun k X => (hadd (fun _ => k) X).trans (by rw [limsup_const])
  calc limsup (fun n => a + b * G n + c * (d + e * E n + g * H n)) atTop
      ≤ limsup (fun n => a + b * G n) atTop +
          limsup (fun n => c * (d + e * E n + g * H n)) atTop := hadd _ _
    _ ≤ (a + b * limsup G atTop) +
          c * (d + e * limsup E atTop + g * limsup H atTop) := by
        gcongr
        · refine (hcst _ _).trans ?_
          rw [ENNReal.limsup_const_mul_of_ne_top hb]
        · rw [ENNReal.limsup_const_mul_of_ne_top hc]
          gcongr
          refine (hadd _ _).trans ?_
          gcongr
          · refine (hcst _ _).trans ?_
            rw [ENNReal.limsup_const_mul_of_ne_top he]
          · rw [ENNReal.limsup_const_mul_of_ne_top hg]
    _ ≤ _ := by gcongr

theorem volume_cube_mul {s ρ : ℝ} (hs : 0 ≤ s) (x : Sp N) :
    volume (cube (s * ρ) x) = ENNReal.ofReal s ^ N * volume (cube ρ x) := by
  rw [volume_cube, volume_cube, ENNReal.ofReal_mul hs, mul_pow]

/-- **The blow-up inequality.** At a point `x₀ ∈ D` where the limit energy measure `μ` has the
finite density `f` along cubes, where `u` is `Lᵖ`-differentiable and where `λ` is continuous,
`𝒵L(x₀,∇u(x₀)) ≤ f`. -/
theorem Zenv_le_density [NeZero N] [Fact (1 ≤ p)] (hp : p ≠ ⊤) {D : Set (Sp N)} (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hLm : Measurable (uncurry L)) {α : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ Zenv L x ξ)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {lam : Sp N → ℝ} (hR3 : LambdaContinuity L lam)
    (v : ℕ → W1p N m p D) (u : W1p N m p D)
    (hconv : Tendsto (fun n => eLpNorm ((v n).toFun - u.toFun) p (volume.restrict D)) atTop (𝓝 0))
    (μ : Measure (Sp N)) [IsFiniteMeasure μ]
    (hcompact : ∀ K : Set (Sp N), IsCompact K → K ⊆ D →
      limsup (fun n => ∫⁻ y in K, Zenv L y ((v n).grad y)) atTop ≤ μ K)
    {x₀ : Sp N} (hx₀ : x₀ ∈ D) {f : ℝ≥0∞} (hf : f < ⊤)
    (hdens : Tendsto (fun r => μ (cube r x₀) / volume (cube r x₀)) (𝓝[>] 0) (𝓝 f))
    (a : Tgt m)
    (hdiff : Tendsto (fun r => (volume (cube r x₀))⁻¹ * ∫⁻ y in cube r x₀,
      ENNReal.ofReal (r⁻¹ ^ p.toReal) * ‖u.toFun y - affX a (u.grad x₀) x₀ y‖ₑ ^ p.toReal)
      (𝓝[>] 0) (𝓝 0))
    (hcont : ContinuousAt lam x₀) :
    Zenv L x₀ (u.grad x₀) ≤ f := by
  set A := u.grad x₀ with hA
  set B := ENNReal.ofReal (betaTilde p.toReal β A)
  set ia := (ENNReal.ofReal α)⁻¹
  have hα0 : ENNReal.ofReal α ≠ 0 := by simpa using hα
  have hia : ia ≠ ⊤ := ENNReal.inv_ne_top.2 hα0
  obtain ⟨ρ, -, hρ0, hρ⟩ := exists_good_cube_radii (μ := μ) D hDo hx₀
  have hρ' : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ0, Eventually.of_forall fun k => (hρ k).1⟩
  have hvpos : ∀ r : ℝ, 0 < r → volume (cube r x₀) ≠ 0 := fun r hr => by
    rw [volume_cube]; exact pow_ne_zero _ (by simpa using hr)
  have hvtop : ∀ r : ℝ, volume (cube r x₀) ≠ ⊤ := fun r => by
    rw [volume_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- Step 1: the estimate for fixed `η > 0` and `s ∈ ]0,1[`
  have claim : ∀ η : ℝ, 0 < η → ∀ s : ℝ, s ∈ Ioo (0 : ℝ) 1 →
      Zenv L x₀ A ≤ ENNReal.ofReal η + (1 + ENNReal.ofReal η) * f +
        B * ((1 - ENNReal.ofReal s ^ N) + ia * (f - ENNReal.ofReal s ^ N * f)) := by
    intro η hη s hs
    set t := ENNReal.ofReal s ^ N with ht
    have httop : t ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have ht0 : t ≠ 0 := pow_ne_zero _ (by simpa using hs.1)
    obtain ⟨Kc, hKc0, hKc⟩ := exists_cutoff_fderiv_bound (N := N) hs
    have hev : ∀ᶠ k in atTop, ∀ y ∈ cube (ρ k) x₀, |lam x₀ - lam y| ≤ η := by
      obtain ⟨δ, hδ, hδlam⟩ := Metric.continuousAt_iff.1 hcont η hη
      have h2 : Tendsto (fun k => ρ k / 2) atTop (𝓝 0) := by
        simpa using hρ0.div_const 2
      filter_upwards [h2.eventually (gt_mem_nhds hδ)] with k hk y hy
      rw [cube_eq_ball (hρ k).1, mem_ball] at hy
      have h := hδlam (hy.trans hk)
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
    set Eu : ℕ → ℝ≥0∞ := fun k => ∫⁻ y in cube (ρ k) x₀,
      ENNReal.ofReal ((ρ k)⁻¹ ^ p.toReal) * ‖u.toFun y - affX a A x₀ y‖ₑ ^ p.toReal with hEu
    set R : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal η +
      (1 + ENNReal.ofReal η) * (μ (cube (ρ k) x₀) / volume (cube (ρ k) x₀)) +
      B * (volume (cube (ρ k) x₀ \ cube (s * ρ k) x₀) / volume (cube (ρ k) x₀) +
        ENNReal.ofReal (Kc ^ p.toReal) * (Eu k / volume (cube (ρ k) x₀)) +
        ia * (μ (closure (cube (ρ k) x₀) \ cube (s * ρ k) x₀) / volume (cube (ρ k) x₀))) with hR
    -- Step 1a: the estimate at the scale `ρ k`
    have hRk : ∀ᶠ k in atTop, Zenv L x₀ A ≤ R k := by
      filter_upwards [hev] with k hk
      obtain ⟨hρk, hclk, hfrk⟩ := hρ k
      set r := ρ k
      have hcl' : closedBall x₀ (r / 2) ⊆ D := by
        rw [← closure_ball x₀ (by positivity : r / 2 ≠ 0), ← cube_eq_ball hρk]; exact hclk
      have hQD : cube r x₀ ⊆ D := subset_closure.trans hclk
      have hQs : cube (s * r) x₀ ⊆ cube r x₀ := cube_mono (mul_le_of_le_one_left hρk.le hs.2.le) x₀
      have hcpt : IsCompact (closure (cube r x₀)) := (isBounded_cube _ _).isCompact_closure
      have hstep := fun n => blowup_step hp hDo hDb hLm hα hβ hR1 hR2 hR3 (v n) a A x₀ hs hρk
        hcl' hk hKc0 (fun y => hKc r x₀ y hρk)
      -- the limsups
      have hG : limsup (fun n => ∫⁻ y in cube r x₀, Zenv L y ((v n).grad y)) atTop ≤
          μ (cube r x₀) := by
        calc _ ≤ limsup (fun n => ∫⁻ y in closure (cube r x₀), Zenv L y ((v n).grad y)) atTop :=
              limsup_le_limsup (Eventually.of_forall fun n => lintegral_mono_set subset_closure)
          _ ≤ μ (closure (cube r x₀)) := hcompact _ hcpt hclk
          _ ≤ μ (cube r x₀) := by
              rw [closure_eq_self_union_frontier]
              exact (measure_union_le _ _).trans (by rw [hfrk, add_zero])
      have hH : limsup (fun n => ∫⁻ y in cube r x₀ \ cube (s * r) x₀,
          Zenv L y ((v n).grad y)) atTop ≤ μ (closure (cube r x₀) \ cube (s * r) x₀) := by
        calc _ ≤ limsup (fun n => ∫⁻ y in closure (cube r x₀) \ cube (s * r) x₀,
                Zenv L y ((v n).grad y)) atTop :=
              limsup_le_limsup (Eventually.of_forall fun n =>
                lintegral_mono_set (sdiff_subset_sdiff_left subset_closure))
          _ ≤ _ := hcompact _ (hcpt.diff (isOpen_cube _ _)) (sdiff_subset.trans hclk)
      have hE : limsup (fun n => ∫⁻ y in cube r x₀, ENNReal.ofReal (r⁻¹ ^ p.toReal) *
          ‖(v n).toFun y - affX a A x₀ y‖ₑ ^ p.toReal) atTop ≤ Eu k := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        show _ ≤ ∫⁻ y in cube r x₀, ENNReal.ofReal (r⁻¹ ^ p.toReal) *
          ‖u.toFun y - affX a A x₀ y‖ₑ ^ p.toReal
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact limsup_lintegral_rpow_le hp hQD (fun n => (v n).memLp.1) u.memLp.1
          (lipschitzWith_affineMap a A x₀).continuous.aestronglyMeasurable hconv
      have hlim := (le_of_eq (limsup_const (f := (atTop : Filter ℕ)) _).symm).trans
        ((limsup_le_limsup (Eventually.of_forall hstep)).trans
          (limsup_aff_le (by finiteness) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hia hG hE hH))
      -- divide by `|Q_ρ|`
      have h0 := hvpos r hρk
      have h1 := hvtop r
      refine (le_of_eq (ENNReal.mul_div_cancel_right h0 h1).symm).trans
        ((ENNReal.div_le_div_right hlim _).trans_eq ?_)
      simp only [hR, ENNReal.add_div, mul_div_assoc, ENNReal.div_self h0 h1, mul_one]
      rfl
    -- Step 1b: the limits of the normalized quantities
    have hsρ : Tendsto (fun k => s * ρ k) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hρ0.const_mul s,
        Eventually.of_forall fun k => mul_pos hs.1 (hρ k).1⟩
    have hTQ := hdens.comp hρ'
    have hTs := hdens.comp hsρ
    have hTlayer : ∀ k, volume (cube (ρ k) x₀ \ cube (s * ρ k) x₀) / volume (cube (ρ k) x₀) =
        1 - t := by
      intro k
      have hQs : cube (s * ρ k) x₀ ⊆ cube (ρ k) x₀ :=
        cube_mono (mul_le_of_le_one_left (hρ k).1.le hs.2.le) x₀
      rw [measure_sdiff hQs (isOpen_cube _ _).measurableSet.nullMeasurableSet (hvtop _),
        volume_cube_mul hs.1.le, ENNReal.sub_div (fun _ _ => hvpos _ (hρ k).1),
        ENNReal.div_self (hvpos _ (hρ k).1) (hvtop _),
        ENNReal.mul_div_cancel_right (hvpos _ (hρ k).1) (hvtop _)]
    have hTΛ : ∀ k, μ (closure (cube (ρ k) x₀) \ cube (s * ρ k) x₀) / volume (cube (ρ k) x₀) =
        μ (cube (ρ k) x₀) / volume (cube (ρ k) x₀) -
          t * (μ (cube (s * ρ k) x₀) / volume (cube (s * ρ k) x₀)) := by
      intro k
      have hQs : cube (s * ρ k) x₀ ⊆ closure (cube (ρ k) x₀) :=
        (cube_mono (mul_le_of_le_one_left (hρ k).1.le hs.2.le) x₀).trans subset_closure
      have hcl : μ (closure (cube (ρ k) x₀)) = μ (cube (ρ k) x₀) := by
        refine le_antisymm ?_ (measure_mono subset_closure)
        rw [closure_eq_self_union_frontier]
        exact (measure_union_le _ _).trans (by rw [(hρ k).2.2, add_zero])
      rw [measure_sdiff hQs (isOpen_cube _ _).measurableSet.nullMeasurableSet (measure_ne_top _ _),
        hcl, ENNReal.sub_div (fun _ _ => hvpos _ (hρ k).1), volume_cube_mul hs.1.le,
        ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ ht0 httop]
    have hTE : Tendsto (fun k => Eu k / volume (cube (ρ k) x₀)) atTop (𝓝 0) := by
      refine (hdiff.comp hρ').congr fun k => ?_
      simp only [Function.comp, hEu, div_eq_mul_inv, mul_comm]
    have hRlim : Tendsto R atTop (𝓝 (ENNReal.ofReal η + (1 + ENNReal.ofReal η) * f +
        B * ((1 - t) + ENNReal.ofReal (Kc ^ p.toReal) * 0 + ia * (f - t * f)))) := by
      refine (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hTQ (Or.inr (by finiteness)))).add
        (ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top))
      refine ((tendsto_const_nhds.congr fun k => (hTlayer k).symm).add
        (ENNReal.Tendsto.const_mul hTE (Or.inr ENNReal.ofReal_ne_top))).add
        (ENNReal.Tendsto.const_mul ?_ (Or.inr hia))
      refine (ENNReal.Tendsto.sub hTQ (ENNReal.Tendsto.const_mul hTs (Or.inr httop))
        (Or.inl hf.ne)).congr fun k => (hTΛ k).symm
    have h := ge_of_tendsto hRlim hRk
    simpa only [mul_zero, add_zero] using h
  -- Step 2: `η → 0`, `s → 1`
  set ηj : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hηj
  have hηpos : ∀ j, 0 < ηj j := fun j => by positivity
  have hηle : ∀ j, ηj j ≤ 1 := fun j => by
    simp only [hηj]; rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hη0 : Tendsto ηj atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set sj : ℕ → ℝ := fun j => 1 - ηj j / 2 with hsj_def
  have hsj : ∀ j, sj j ∈ Ioo (0 : ℝ) 1 := fun j =>
    ⟨by simp only [hsj_def]; linarith [hηle j], by simp only [hsj_def]; linarith [hηpos j]⟩
  have hs1 : Tendsto sj atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hη0.div_const 2)
  have htj : Tendsto (fun j => ENNReal.ofReal (sj j) ^ N) atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.pow (n := N) (ENNReal.tendsto_ofReal hs1)
    simpa using h
  have hlim : Tendsto (fun j => ENNReal.ofReal (ηj j) + (1 + ENNReal.ofReal (ηj j)) * f +
      B * ((1 - ENNReal.ofReal (sj j) ^ N) + ia * (f - ENNReal.ofReal (sj j) ^ N * f)))
      atTop (𝓝 (0 + (1 + 0) * f + B * ((1 - 1) + ia * (f - 1 * f)))) := by
    have he : Tendsto (fun j => ENNReal.ofReal (ηj j)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hη0
    refine (he.add (ENNReal.Tendsto.mul_const (tendsto_const_nhds.add he) (Or.inr hf.ne))).add
      (ENNReal.Tendsto.const_mul ?_ (Or.inr (by finiteness)))
    refine (ENNReal.Tendsto.sub tendsto_const_nhds htj (Or.inl ENNReal.one_ne_top)).add
      (ENNReal.Tendsto.const_mul ?_ (Or.inr hia))
    exact ENNReal.Tendsto.sub tendsto_const_nhds
      (ENNReal.Tendsto.mul_const htj (Or.inr hf.ne)) (Or.inl hf.ne)
  have h := ge_of_tendsto' hlim fun j => claim (ηj j) (hηpos j) (sj j) (hsj j)
  simpa using h

/-! ### Lower semicontinuity and the lower bound -/

/-- **Lower semicontinuity of `v ↦ ∫_D 𝒵L(x,∇v)`** for the `Lᵖ(D)`-convergence of
`W^{1,p}(D;ℝᵐ)`, under (R₁)–(R₃) (blow-up method). -/
theorem lintegral_Zenv_le_liminf [NeZero N] [Fact (1 ≤ p)] (hp : p ≠ ⊤) {D : Set (Sp N)}
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hLm : Measurable (uncurry L)) {α : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ L x ξ)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {lam : Sp N → ℝ} (hΛ : InClassLambda lam) (hR3 : LambdaContinuity L lam)
    (v : ℕ → W1p N m p D) (u : W1p N m p D) (hv : Tendsto v atTop (𝓝 u)) :
    ∫⁻ x in D, Zenv L x (u.grad x) ≤
      liminf (fun n => ∫⁻ x in D, Zenv L x ((v n).grad x)) atTop := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hR1' : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ Zenv L x ξ := le_Zenv hp hR1
  set E : ℕ → ℝ≥0∞ := fun n => ∫⁻ x in D, Zenv L x ((v n).grad x) with hE
  set ℓ := liminf E atTop
  by_cases hℓ : ℓ = ⊤
  · rw [hℓ]; exact le_top
  -- a subsequence realizing the lower limit, with bounded energies
  obtain ⟨φ₁, hφ₁E, hφ₁⟩ := exists_seq_tendsto_liminf (u := E) (f := atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hφ₁E.eventually (gt_mem_nhds (ENNReal.lt_add_right hℓ one_ne_zero)))
  set w : ℕ → W1p N m p D := fun n => v (φ₁ (n + N₀)) with hw
  have hshift : Tendsto (fun n => φ₁ (n + N₀)) atTop atTop :=
    hφ₁.comp (tendsto_add_atTop_nat N₀)
  have hwE : Tendsto (fun n => ∫⁻ x in D, Zenv L x ((w n).grad x)) atTop (𝓝 ℓ) :=
    hφ₁E.comp (tendsto_add_atTop_nat N₀)
  have hwb : ∀ n, ∫⁻ x in D, Zenv L x ((w n).grad x) ≤ ℓ + 1 := fun n =>
    (hN₀ (n + N₀) (Nat.le_add_left _ _)).le
  -- the limit energy measure
  have hmeas : ∀ n, AEMeasurable (fun x => Zenv L x ((w n).grad x)) (volume.restrict D) :=
    fun n => aemeasurable_Zenv_comp hp1 hp hLm hβ hR2 hΛ.1.1 hR3
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      (w n).memLp_grad.1.aemeasurable
  obtain ⟨φ₂, μ, hφ₂, hμfin, -, hopen, hcompact⟩ :=
    citedMeasureLimit_holds D hDo hDb (fun n x => Zenv L x ((w n).grad x)) hmeas
      ⟨ℓ + 1, ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hℓ, ENNReal.one_lt_top⟩, hwb⟩
  have hμD : μ D ≤ ℓ := by
    refine (hopen D hDo subset_rfl).trans (le_of_eq ?_)
    exact (hwE.comp hφ₂.tendsto_atTop).liminf_eq
  -- convergence in `Lᵖ(D)` of the extracted subsequence
  have hz : Tendsto (fun n => w (φ₂ n)) atTop (𝓝 u) :=
    hv.comp (hshift.comp hφ₂.tendsto_atTop)
  have hconv : Tendsto (fun n => eLpNorm ((w (φ₂ n)).toFun - u.toFun) p (volume.restrict D))
      atTop (𝓝 0) := by
    have h := tendsto_iff_edist_tendsto_0.1 hz
    simpa only [W1p.edist_def] using h
  -- the a.e. blow-up inequality
  have hfin : ∀ᵐ x ∂volume, μ.rnDeriv volume x < ⊤ :=
    ae_lt_top (Measure.measurable_rnDeriv μ volume) (Measure.lintegral_rnDeriv_lt_top μ volume).ne
  have hdens := ae_tendsto_measure_ratio_cube_rnDeriv (μ := μ)
  have hdiff := citedLpDifferentiability (m := m) hp1 hp hDo u
  have hcont := ae_continuousAt_of_inClassLambda hΛ
  have hpt : ∀ᵐ x ∂volume.restrict D, Zenv L x (u.grad x) ≤ μ.rnDeriv volume x := by
    rw [ae_restrict_iff' hDo.measurableSet]
    filter_upwards [hfin, hdens, hdiff, hcont] with x hxf hxd hxdiff hxc hxD
    obtain ⟨a, ha⟩ := hxdiff hxD
    exact Zenv_le_density hp hDo hDb hLm hα hβ hR1' hR2 hR3 (fun n => w (φ₂ n)) u hconv μ
      (fun K hK hKD => hcompact K hK hKD) hxD hxf hxd a ha hxc
  calc ∫⁻ x in D, Zenv L x (u.grad x) ≤ ∫⁻ x in D, μ.rnDeriv volume x := lintegral_mono_ae hpt
    _ ≤ μ D := rnDeriv_lintegral_le_measure hDo.measurableSet
    _ ≤ ℓ := hμD

/-- **Lower bound of the relaxation**: `∫_D 𝒵L(x,∇u) ≤ lscEnv (v ↦ ∫_D L(x,∇v)) u`. -/
theorem lintegral_Zenv_le_lscEnv [NeZero N] [Fact (1 ≤ p)] (hp : p ≠ ⊤) {D : Set (Sp N)}
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hLm : Measurable (uncurry L)) {α : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ L x ξ)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    {lam : Sp N → ℝ} (hΛ : InClassLambda lam) (hR3 : LambdaContinuity L lam)
    (u : W1p N m p D) :
    ∫⁻ x in D, Zenv L x (u.grad x) ≤
      lscEnv (fun v : W1p N m p D => ∫⁻ x in D, L x (v.grad x)) u := by
  have hZL : ∀ x ξ, Zenv L x ξ ≤ L x ξ := fun x ξ => by
    refine (iInf₂_le (0 : Sp N → Tgt m) ⟨⟨0, LipschitzWith.const 0⟩, fun _ _ => rfl⟩).trans ?_
    have h0 : (fun y : Sp N => L x (ξ + fderiv ℝ (0 : Sp N → Tgt m) y)) = fun _ => L x ξ := by
      funext y; simp
    rw [h0, setLIntegral_const, volume_Ycube, mul_one]
  refine le_iInf₂ fun v hv => ?_
  exact (lintegral_Zenv_le_liminf hp hDo hDb hLm hα hβ hR1 hR2 hΛ hR3 v u hv).trans
    (liminf_le_liminf (Eventually.of_forall fun n => lintegral_mono fun x => hZL x _))

end StochHomog
