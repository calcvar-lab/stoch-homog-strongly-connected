import StochHomog.RelaxLower
import Homogenization.DensityZaff
import Homogenization.Step4
import Homogenization.Step3

/-!
# Upper bound in the relaxation of singular integrals: the recovery sequence

Third part of the proof of Theorem `Appendix-Singular-relax-Theorem` (`CitedSingularRelaxation`).
For `u ∈ W^{1,p}(D;ℝᵐ)` whose gradient is locally constant at almost every point of `D`
(`IsLocConstGrad`), and for `η, ε > 0`, we build `ψ ∈ W^{1,p}(D;ℝᵐ)` with
`∫_D |ψ - u|ᵖ ≤ εᵖ |D|` and
`∫_D L(x,∇ψ) ≤ η|D| + (1+η)(2η|D| + (1+η)∫_D 𝒵L(x,∇u))`.

Construction: a Vitali covering of `D` by disjoint cubes `Q_ρ(c)` centred at points `c` where
`∇u` is locally constant (`= ξ_c`) and `λ` is continuous (`ae_continuousAt_of_inClassLambda`),
small enough that `|λ - λ(c)| ≤ η` on `Q_ρ(c)`; on each cube the rescaled copy of an
`η`-optimal `W^{1,∞}_0` corrector `φ_c` of `𝒵L(c,ξ_c)` (`zcopy`) is added to `u`, and the
pieces are glued by `W1p0.tsum_of_disjoint`. (R₃) for `L` transfers the cell energy from `c` to
the points of the cube, and (R₃) for `𝒵L` (`Zenv_le_of_lambda`) brings `𝒵L(c,ξ_c)` back to
`𝒵L(x,∇u(x))`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### A fine Vitali covering by cubes, indexed by `ℕ` -/

/-- **Vitali covering theorem for a fine family of centred cubes.** If `P` is an admissibility
condition on centred cubes `Q_{2r}(c) = B_∞(c,r)` with `B̄(c,r) ⊆ A`, and every point of a set `G`
of full measure in `A` is the centre of admissible cubes of arbitrarily small size, then a
sequence of pairwise disjoint admissible cubes (or empty cubes, `r = 0`) covers `A` up to a null
set. -/
theorem exists_nat_vitali_fine [NeZero N] {A G : Set (Sp N)} (hAG : volume (A \ G) = 0)
    (P : Sp N × ℝ → Prop) (hPA : ∀ a, P a → 0 < a.2 ∧ closedBall a.1 a.2 ⊆ A)
    (hfine : ∀ x ∈ G, ∀ ε > (0 : ℝ), ∃ r, r ≤ ε ∧ P (x, r)) :
    ∃ c : ℕ → Sp N × ℝ, (∀ n, (c n).2 = 0 ∨ P (c n)) ∧
      (Pairwise fun i j => Disjoint (cube (2 * (c i).2) (c i).1) (cube (2 * (c j).2) (c j).1)) ∧
      volume (A \ ⋃ n, cube (2 * (c n).2) (c n).1) = 0 := by
  classical
  set t : Set (Sp N × ℝ) := {a | P a}
  obtain ⟨u, hut, huc, hud, hcov⟩ := Vitali.exists_disjoint_covering_ae volume G t
    ((3 : ℝ≥0) ^ N) (fun a => a.2) (fun a => a.1) (fun a => Metric.closedBall a.1 a.2)
    (fun a _ => subset_rfl)
    (fun a ha => by
      have h0 := (hPA a ha).1
      rw [Real.volume_pi_closedBall _ (by linarith), Real.volume_pi_closedBall _ h0.le,
        Fintype.card_fin]
      refine le_of_eq ?_
      rw [show (2 * (3 * a.2)) ^ N = (3 : ℝ) ^ N * (2 * a.2) ^ N by
          rw [show 2 * (3 * a.2) = 3 * (2 * a.2) by ring, mul_pow],
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp)
    (fun a ha => ⟨a.1, Metric.ball_subset_interior_closedBall
      (Metric.mem_ball_self (hPA a ha).1)⟩)
    (fun a _ => Metric.isClosed_closedBall)
    (fun x hx ε hε => by
      obtain ⟨r, hr, hP⟩ := hfine x hx ε hε
      exact ⟨(x, r), hP, hr, rfl⟩)
  -- an injective enumeration of `u`
  obtain ⟨f, hfinj⟩ := Set.countable_iff_exists_injective.1 huc
  let e : ℕ → Option u := fun n =>
    if h : ∃ a : u, f a = n then some (Classical.choose h) else none
  have he1 : ∀ a : u, e (f a) = some a := by
    intro a
    have h : ∃ b : u, f b = f a := ⟨a, rfl⟩
    simp only [e, dif_pos h, Option.some.injEq]
    exact hfinj (Classical.choose_spec h)
  have he2 : ∀ n (a : u), e n = some a → f a = n := by
    intro n a h
    simp only [e] at h
    split_ifs at h with h'
    · rw [Option.some.injEq] at h
      rw [← h]
      exact Classical.choose_spec h'
  let c : ℕ → Sp N × ℝ := fun n => (e n).elim (0, 0) fun a => (a : Sp N × ℝ)
  have hcnone : ∀ n, e n = none → cube (2 * (c n).2) (c n).1 = ∅ := by
    intro n h
    simp only [c, h, Option.elim_none, mul_zero]
    exact cube_zero_eq_empty _
  have hcsome : ∀ n (a : u), e n = some a → c n = a := by
    intro n a h
    simp only [c, h, Option.elim_some]
  have hcube : ∀ a ∈ u, cube (2 * a.2) a.1 = Metric.ball a.1 a.2 := fun a ha =>
    (ball_eq_cube (hPA a (hut ha)).1 a.1).symm
  refine ⟨c, fun n => ?_, fun i j hij => ?_, ?_⟩
  · rcases hen : e n with _ | a
    · left; simp only [c, hen, Option.elim_none]
    · right; rw [hcsome n a hen]; exact hut a.2
  · rcases hei : e i with _ | a
    · rw [hcnone i hei]; exact Set.empty_disjoint _
    rcases hej : e j with _ | b
    · rw [hcnone j hej]; exact Set.disjoint_empty _
    rw [hcsome i a hei, hcsome j b hej, hcube _ a.2, hcube _ b.2]
    have hab : a ≠ b := by
      rintro rfl
      exact hij ((he2 i a hei).symm.trans (he2 j a hej))
    exact (hud a.2 b.2 (fun h => hab (Subtype.ext h))).mono ball_subset_closedBall
      ball_subset_closedBall
  · refine measure_mono_null (t := (A \ G) ∪ (G \ ⋃ a ∈ u, closedBall a.1 a.2) ∪
      ⋃ a ∈ u, sphere a.1 a.2) ?_ (measure_union_null (measure_union_null hAG hcov)
        ((measure_biUnion_null_iff huc).2 fun a _ => Measure.addHaar_sphere volume _ _))
    rintro x ⟨hxA, hxc⟩
    by_cases hxG : x ∈ G
    · by_cases hxB : x ∈ ⋃ a ∈ u, closedBall a.1 a.2
      · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxB
        refine Or.inr (mem_iUnion₂.2 ⟨a, ha, ?_⟩)
        have hxnb : x ∉ ball a.1 a.2 := fun h => hxc (mem_iUnion.2 ⟨f ⟨a, ha⟩, by
          rw [hcsome _ ⟨a, ha⟩ (he1 ⟨a, ha⟩), hcube a ha]; exact h⟩)
        rw [← ball_union_sphere] at hxa
        exact hxa.resolve_left hxnb
      · exact Or.inl (Or.inr ⟨hxG, hxB⟩)
    · exact Or.inl (Or.inl ⟨hxA, hxG⟩)

/-! ### Lipschitz functions with bounded support are in `W^{1,p}_0` -/

theorem lipschitz_mem_W1p0 {p : ℝ≥0∞} {U : Set (Sp N)} (hU : Bornology.IsBounded U)
    {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ) (h0 : ∀ y ∉ U, φ y = 0) :
    (φ, fderiv ℝ φ) ∈ W1p0 p U := by
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.intro hU.isCompact_closure fun y hy => h0 y fun h => hy (subset_closure h)
  refine ⟨h0, hK.continuous.memLp_of_hasCompactSupport hcs, ?_,
    LipschitzWith.hasWeakGrad hK univ⟩
  exact (hcs.fderiv (𝕜 := ℝ)).memLp_of_bound (measurable_fderiv ℝ φ).aestronglyMeasurable K
    (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hK)

/-- A `K`-Lipschitz function vanishing off the unit cube `Q_1(0)` is bounded by `K`. -/
theorem norm_le_of_lipschitz_cube [NeZero N] {φ : Sp N → Tgt m} {K : ℝ≥0}
    (hK : LipschitzWith K φ) (h0 : ∀ y ∉ cube 1 (0 : Sp N), φ y = 0) (z : Sp N) :
    ‖φ z‖ ≤ K := by
  by_cases hz : z ∈ cube 1 (0 : Sp N)
  · set z' : Sp N := z + fun _ => 1
    have hz' : z' ∉ cube 1 (0 : Sp N) := by
      intro h
      have i : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
      have h1 := (h i (mem_univ i)).2
      have h2 := (hz i (mem_univ i)).1
      simp only [z', Pi.add_apply, Pi.zero_apply, zero_add] at h1 h2
      linarith
    have hd : dist z z' ≤ 1 := by
      rw [dist_eq_norm]
      simp only [z', sub_add_cancel_left, norm_neg]
      exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ => by simp
    calc ‖φ z‖ = dist (φ z) (φ z') := by rw [h0 _ hz', dist_zero_right]
      _ ≤ K * dist z z' := hK.dist_le_mul _ _
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one _
  · rw [h0 z hz, norm_zero]; exact K.2

/-! ### The energy on one cube -/

theorem zcopy_zero_radius (φ : Sp N → Tgt m) (c : Sp N) : zcopy φ 0 c = 0 := by
  funext x; simp [zcopy]

/-- **Energy of the corrector on one cube.** If `φ` is `η`-optimal for `𝒵L(x,ξ)`, `|λ - λ(x)| ≤ η`
on `Q = Q_s(x)` and `∇u = ξ` a.e. on `Q`, then the rescaled copy `w` of `φ` satisfies
`∫_Q L(y, ξ + ∇w) ≤ η|Q| + (1+η)(2η|Q| + (1+η)∫_Q 𝒵L(y,∇u))`. -/
theorem lintegral_cube_corrector_le {L : Sp N → Mat m N → ℝ≥0∞} (hLm : Measurable (uncurry L))
    {lam : Sp N → ℝ} (hR3 : LambdaContinuity L lam) {η : ℝ}
    {x : Sp N} {s : ℝ} (hs : 0 < s) {ξ : Mat m N} {φ : Sp N → Tgt m}
    (hφ : ∫⁻ y in cube 1 0, L x (ξ + fderiv ℝ φ y) ≤ Zenv L x ξ + ENNReal.ofReal η)
    (hlam : ∀ y ∈ cube s x, |lam y - lam x| ≤ η) {G : Sp N → Mat m N}
    (hG : ∀ᵐ y ∂volume, y ∈ cube s x → G y = ξ) :
    ∫⁻ y in cube s x, L y (ξ + fderiv ℝ (zcopy φ s x) y) ≤
      ENNReal.ofReal η * volume (cube s x) + (1 + ENNReal.ofReal η) *
        (2 * ENNReal.ofReal η * volume (cube s x) +
          (1 + ENNReal.ofReal η) * ∫⁻ y in cube s x, Zenv L y (G y)) := by
  set Q := cube s x with hQ
  set e := ENNReal.ofReal η
  have hQm : MeasurableSet Q := (isOpen_cube _ _).measurableSet
  have hV : volume Q = ENNReal.ofReal (s ^ N) := by
    rw [hQ, volume_cube, ENNReal.ofReal_pow hs.le]
  -- (R₃) for `L`: from the points of the cube to its centre
  have h1 : ∫⁻ y in Q, L y (ξ + fderiv ℝ (zcopy φ s x) y) ≤
      e * volume Q + (1 + e) * ∫⁻ y in Q, L x (ξ + fderiv ℝ (zcopy φ s x) y) := by
    calc ∫⁻ y in Q, L y (ξ + fderiv ℝ (zcopy φ s x) y)
        ≤ ∫⁻ y in Q, (e + (1 + e) * L x (ξ + fderiv ℝ (zcopy φ s x) y)) := by
          refine setLIntegral_mono' hQm fun y hy => (hR3 y x _).trans ?_
          have h := ENNReal.ofReal_le_ofReal (hlam y hy)
          calc ENNReal.ofReal |lam y - lam x| * (1 + L x (ξ + fderiv ℝ (zcopy φ s x) y)) +
                L x (ξ + fderiv ℝ (zcopy φ s x) y)
              ≤ e * (1 + L x (ξ + fderiv ℝ (zcopy φ s x) y)) +
                L x (ξ + fderiv ℝ (zcopy φ s x) y) := by gcongr
            _ = _ := by ring
      _ = e * volume Q + (1 + e) * ∫⁻ y in Q, L x (ξ + fderiv ℝ (zcopy φ s x) y) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (by finiteness)]
  -- the rescaled cell energy
  have h2 : ∫⁻ y in Q, L x (ξ + fderiv ℝ (zcopy φ s x) y) ≤
      volume Q * Zenv L x ξ + e * volume Q := by
    rw [hQ, lintegral_zcopy hs x (L x) φ ξ, ← hV]
    calc volume Q * ∫⁻ y in cube 1 0, L x (ξ + fderiv ℝ φ y) ≤ volume Q * (Zenv L x ξ + e) := by
          gcongr
      _ = _ := by ring
  -- (R₃) for `𝒵L`: from the centre back to the points of the cube
  have h3 : volume Q * Zenv L x ξ ≤ e * volume Q + (1 + e) * ∫⁻ y in Q, Zenv L y (G y) := by
    calc volume Q * Zenv L x ξ = ∫⁻ _ in Q, Zenv L x ξ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in Q, (e + (1 + e) * Zenv L y (G y)) := by
          refine lintegral_mono_ae ((ae_restrict_iff' hQm).2 ?_)
          filter_upwards [hG] with y hy hyQ
          rw [hy hyQ]
          refine (Zenv_le_of_lambda hLm hR3 x y ξ).trans ?_
          have h := ENNReal.ofReal_le_ofReal (hlam y hyQ)
          rw [abs_sub_comm] at h
          gcongr
      _ = e * volume Q + (1 + e) * ∫⁻ y in Q, Zenv L y (G y) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (by finiteness)]
  calc ∫⁻ y in Q, L y (ξ + fderiv ℝ (zcopy φ s x) y)
      ≤ e * volume Q + (1 + e) * (volume Q * Zenv L x ξ + e * volume Q) := by
        refine h1.trans ?_; gcongr
    _ ≤ e * volume Q + (1 + e) * ((e * volume Q + (1 + e) * ∫⁻ y in Q, Zenv L y (G y)) +
          e * volume Q) := by gcongr
    _ = _ := by ring

/-! ### The recovery sequence -/

/-- `u + w ∈ W^{1,p}(D)` for `u ∈ W^{1,p}(D)` and `w ∈ W^{1,p}_0(D)`. -/
noncomputable def W1p.addW1p0' {p : ℝ≥0∞} [Fact (1 ≤ p)] {D : Set (Sp N)} (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (u : W1p N m p D)
    {W : (Sp N → Tgt m) × (Sp N → Mat m N)} (hW : W ∈ W1p0 p D) : W1p N m p D where
  toFun := u.toFun + W.1
  grad := u.grad + W.2
  memLp := memLp_add' u.memLp (hW.2.1.restrict D)
  memLp_grad := memLp_add' u.memLp_grad (hW.2.2.1.restrict D)
  weak := HasWeakGrad.add hDo hDb u.memLp u.memLp_grad (hW.2.1.restrict D)
    (hW.2.2.1.restrict D) u.weak (hW.2.2.2.mono (subset_univ D))

/-- `∇u` is locally constant at almost every point of `D`. -/
def IsLocConstGrad {p : ℝ≥0∞} {D : Set (Sp N)} (u : W1p N m p D) : Prop :=
  volume (D \ {x | ∃ r > (0 : ℝ), ∃ ξ : Mat m N, ball x r ⊆ D ∧
    ∀ᵐ y ∂volume, y ∈ ball x r → u.grad y = ξ}) = 0

set_option maxHeartbeats 1600000 in
/-- **The recovery construction.** For `u ∈ W^{1,p}(D)` with locally constant gradient a.e. and
`η, ε > 0`, there is `ψ ∈ W^{1,p}(D)` with `∫_D |ψ - u|ᵖ ≤ εᵖ|D|` and
`∫_D L(x,∇ψ) ≤ η|D| + (1+η)(2η|D| + (1+η)∫_D 𝒵L(x,∇u))`. -/
theorem exists_recovery [NeZero N] {q : ℝ} [hP : Fact (1 ≤ ENNReal.ofReal q)] {D : Set (Sp N)}
    (hDo : IsOpen D) (hDb : Bornology.IsBounded D) {L : Sp N → Mat m N → ℝ≥0∞}
    (hLm : Measurable (uncurry L)) {α β : ℝ} (hα : 0 < α)
    (hR1 : ∀ x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ q ≤ L x ξ)
    (hR2 : ∀ x ξ, Zenv L x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ q))
    {lam : Sp N → ℝ} (hΛ : InClassLambda lam) (hR3 : LambdaContinuity L lam)
    (u : W1p N m (ENNReal.ofReal q) D) (hu : IsLocConstGrad u) {η : ℝ} (hη : 0 < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : W1p N m (ENNReal.ofReal q) D,
      (∫⁻ x in D, ‖ψ.toFun x - u.toFun x‖ₑ ^ q ≤ ENNReal.ofReal ε ^ q * volume D) ∧
      ∫⁻ x in D, L x (ψ.grad x) ≤ ENNReal.ofReal η * volume D + (1 + ENNReal.ofReal η) *
        (2 * ENNReal.ofReal η * volume D +
          (1 + ENNReal.ofReal η) * ∫⁻ x in D, Zenv L x (u.grad x)) := by
  classical
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.1 hP.out
  have hq0 : 0 < q := by linarith
  have hqt : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  set e := ENNReal.ofReal η with he
  set E : Set (Sp N) := {x | ∃ r > (0 : ℝ), ∃ ξ : Mat m N, ball x r ⊆ D ∧
    ∀ᵐ y ∂volume, y ∈ ball x r → u.grad y = ξ} with hE
  -- the local data: radius `ρ x`, slope `ξ x`, corrector `φ x`, Lipschitz constant `K x`
  have hloc : ∀ x, ∃ r : ℝ, ∃ ξ : Mat m N, x ∈ E →
      0 < r ∧ ball x r ⊆ D ∧ ∀ᵐ y ∂volume, y ∈ ball x r → u.grad y = ξ := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨r, hr, ξ, h1, h2⟩ := hx
      exact ⟨r, ξ, fun _ => ⟨hr, h1, h2⟩⟩
    · exact ⟨1, 0, fun h => absurd h hx⟩
  choose ρ ξ hρξ using hloc
  have hopt : ∀ x, ∃ φ : Sp N → Tgt m, φ ∈ (W1inf0 (cube 1 (0 : Sp N)) : Set (Sp N → Tgt m)) ∧
      ∫⁻ y in cube 1 0, L x (ξ x + fderiv ℝ φ y) ≤ Zenv L x (ξ x) + e := by
    intro x
    have hfin : Zenv L x (ξ x) < ⊤ :=
      (hR2 x (ξ x)).trans_lt (by finiteness)
    have hlt : Zenv L x (ξ x) < Zenv L x (ξ x) + e :=
      ENNReal.lt_add_right hfin.ne (by simpa [he] using hη)
    rw [Zenv_eq_ZU] at hlt
    obtain ⟨φ, h1⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hφ, hφlt⟩ := iInf_lt_iff.1 h1
    refine ⟨φ, hφ, ?_⟩
    rw [Zenv_eq_ZU]
    exact hφlt.le
  choose φ hφW hφE using hopt
  choose K hK using fun x => (hφW x).1
  -- the good centres
  set G : Set (Sp N) := E ∩ {x | ContinuousAt lam x} with hG
  have hDG : volume (D \ G) = 0 := by
    have hc := ae_continuousAt_of_inClassLambda hΛ
    refine measure_mono_null (t := (D \ E) ∪ {x | ¬ ContinuousAt lam x}) ?_
      (measure_union_null hu (ae_iff.1 hc))
    rintro x ⟨hxD, hxG⟩
    by_cases hxE : x ∈ E
    · exact Or.inr fun h => hxG ⟨hxE, h⟩
    · exact Or.inl ⟨hxD, hxE⟩
  -- the admissible cubes
  set P : Sp N × ℝ → Prop := fun a => a.1 ∈ G ∧ 0 < a.2 ∧ a.2 < ρ a.1 ∧
    (∀ y ∈ closedBall a.1 a.2, |lam y - lam a.1| ≤ η) ∧ 2 * a.2 * K a.1 ≤ ε with hP_def
  have hPA : ∀ a, P a → 0 < a.2 ∧ closedBall a.1 a.2 ⊆ D := fun a ha =>
    ⟨ha.2.1, (closedBall_subset_ball ha.2.2.1).trans (hρξ a.1 ha.1.1).2.1⟩
  have hfine : ∀ x ∈ G, ∀ ε₀ > (0 : ℝ), ∃ r, r ≤ ε₀ ∧ P (x, r) := by
    intro x hx ε₀ hε₀
    obtain ⟨δ, hδ, hδlam⟩ := Metric.continuousAt_iff.1 hx.2 η hη
    have hρx := (hρξ x hx.1).1
    set r := min (min ε₀ (ρ x / 2)) (min (δ / 2) (ε / (2 * ((K x : ℝ) + 1)))) with hr
    have hK0 : (0 : ℝ) ≤ K x := (K x).2
    have hr0 : 0 < r := by positivity
    have e1 := min_le_left (min ε₀ (ρ x / 2)) (min (δ / 2) (ε / (2 * ((K x : ℝ) + 1))))
    have e2 := min_le_right (min ε₀ (ρ x / 2)) (min (δ / 2) (ε / (2 * ((K x : ℝ) + 1))))
    have e3 := min_le_left ε₀ (ρ x / 2)
    have e4 := min_le_right ε₀ (ρ x / 2)
    have e5 := min_le_left (δ / 2) (ε / (2 * ((K x : ℝ) + 1)))
    have e6 := min_le_right (δ / 2) (ε / (2 * ((K x : ℝ) + 1)))
    refine ⟨r, e1.trans e3, hx, hr0, by linarith, fun y hy => ?_, ?_⟩
    · have hy' : dist y x < δ := (mem_closedBall.1 hy).trans_lt (by linarith)
      have := hδlam hy'
      rw [Real.dist_eq] at this
      exact this.le
    · have h1 : r ≤ ε / (2 * ((K x : ℝ) + 1)) := e2.trans e6
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
  obtain ⟨c, hcP, hcd, hcov⟩ := exists_nat_vitali_fine hDG P hPA hfine
  -- the cubes and the correctors
  set Q : ℕ → Set (Sp N) := fun n => cube (2 * (c n).2) (c n).1 with hQ
  set w : ℕ → Sp N → Tgt m := fun n => zcopy (φ (c n).1) (2 * (c n).2) (c n).1 with hw
  have hQo : ∀ n, IsOpen (Q n) := fun n => isOpen_cube _ _
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => (hQo n).measurableSet
  have hQempty : ∀ n, (c n).2 = 0 → Q n = ∅ := fun n h => by
    simp only [hQ, h, mul_zero]; exact cube_zero_eq_empty _
  have hQball : ∀ n, P (c n) → Q n = ball (c n).1 (c n).2 := fun n h =>
    (ball_eq_cube h.2.1 _).symm
  have hQD : ∀ n, Q n ⊆ D := fun n => by
    rcases hcP n with h | h
    · rw [hQempty n h]; exact empty_subset _
    · rw [hQball n h]; exact ball_subset_closedBall.trans (hPA _ h).2
  have hwzero : ∀ n, (c n).2 = 0 → w n = 0 := fun n h => by
    simp only [hw, h, mul_zero]; exact zcopy_zero_radius _ _
  have hwL : ∀ n, LipschitzWith (K (c n).1) (w n) := fun n => by
    rcases hcP n with h | h
    · rw [hwzero n h]; exact LipschitzWith.const' 0 |>.weaken bot_le
    · exact zcopy_lipschitz (by linarith [h.2.1]) _ (hK _)
  have hw0 : ∀ n, ∀ y ∉ Q n, w n y = 0 := fun n y hy => by
    rcases hcP n with h | h
    · rw [hwzero n h]; rfl
    · exact zcopy_eq_zero (by linarith [h.2.1]) _ (hφW _).2 hy
  have hwb : ∀ n y, ‖w n y‖ ≤ ε := fun n y => by
    rcases hcP n with h | h
    · rw [hwzero n h]; simp [hε.le]
    · have hs : 0 < 2 * (c n).2 := by linarith [h.2.1]
      simp only [hw, zcopy, inv_inv, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      calc 2 * (c n).2 * ‖φ (c n).1 (affMap (2 * (c n).2) (c n).1 y)‖
          ≤ 2 * (c n).2 * K (c n).1 := by
            gcongr; exact norm_le_of_lipschitz_cube (hK _) (hφW _).2 _
        _ ≤ ε := h.2.2.2.2
  have hwmem : ∀ n, (w n, fderiv ℝ (w n)) ∈ W1p0 (ENNReal.ofReal q) (Q n) := fun n =>
    lipschitz_mem_W1p0 (isBounded_cube _ _) (hwL n) (hw0 n)
  have hgoff : ∀ n, ∀ᵐ y ∂volume, y ∉ Q n → fderiv ℝ (w n) y = 0 := fun n => by
    have hfr : ∀ᵐ y ∂volume, y ∉ frontier (Q n) :=
      measure_eq_zero_iff_ae_notMem.1 (volume_frontier_cube _ _)
    filter_upwards [hfr] with y hyf hyQ
    have hyc : y ∈ (closure (Q n))ᶜ := fun h => by
      rw [closure_eq_self_union_frontier] at h
      exact h.elim hyQ hyf
    have hloc : w n =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyc] with z hz
      exact hw0 n z fun h => hz (subset_closure h)
    rw [hloc.fderiv_eq, fderiv_const_apply]
  have hgradQ : ∀ n, ∀ᵐ y ∂volume, y ∈ Q n → u.grad y = ξ (c n).1 := fun n => by
    rcases hcP n with h | h
    · exact Eventually.of_forall fun y hy => by rw [hQempty n h] at hy; exact absurd hy id
    · filter_upwards [(hρξ _ h.1.1).2.2] with y hy hyQ
      rw [hQball n h] at hyQ
      exact hy (ball_subset_ball h.2.2.1.le hyQ)
  -- the energy on each cube
  set V : ℕ → ℝ≥0∞ := fun n => volume (Q n) with hV
  set Z : ℕ → ℝ≥0∞ := fun n => ∫⁻ y in Q n, Zenv L y (u.grad y) with hZ
  have hBn : ∀ n, ∫⁻ y in Q n, L y (ξ (c n).1 + fderiv ℝ (w n) y) ≤
      e * V n + (1 + e) * (2 * e * V n + (1 + e) * Z n) := fun n => by
    rcases hcP n with h | h
    · simp only [hV, hZ, hQempty n h, Measure.restrict_empty, lintegral_zero_measure,
        measure_empty, mul_zero, add_zero, zero_le]
    · have hs : 0 < 2 * (c n).2 := by linarith [h.2.1]
      refine lintegral_cube_corrector_le hLm hR3 hs (hφE _) (fun y hy => ?_) (hgradQ n)
      have hy' : y ∈ Q n := hy
      rw [hQball n h] at hy'
      exact h.2.2.2.1 y (ball_subset_closedBall hy')
  -- finiteness of the limit energy
  have hgradfin : ∫⁻ x in D, ‖u.grad x‖ₑ ^ q < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by simp; linarith : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top u.memLp_grad.2
    rwa [hqt] at h
  have hZfin : ∫⁻ x in D, Zenv L x (u.grad x) < ⊤ := by
    calc ∫⁻ x in D, Zenv L x (u.grad x) ≤ ∫⁻ x in D, ENNReal.ofReal β * (1 + ‖u.grad x‖ₑ ^ q) :=
          lintegral_mono fun x => hR2 x _
      _ = ENNReal.ofReal β * (volume D + ∫⁻ x in D, ‖u.grad x‖ₑ ^ q) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.2 ⟨hDb.measure_lt_top, hgradfin⟩)
  -- summing over the cubes
  have hVsum : ∑' n, V n ≤ volume D := by
    rw [hV, ← measure_iUnion hcd hQm]; exact measure_mono (iUnion_subset hQD)
  have hZsum : ∑' n, Z n ≤ ∫⁻ x in D, Zenv L x (u.grad x) := by
    rw [hZ, ← lintegral_iUnion hQm hcd]; exact lintegral_mono_set (iUnion_subset hQD)
  set Bfin := e * volume D + (1 + e) * (2 * e * volume D +
    (1 + e) * ∫⁻ x in D, Zenv L x (u.grad x)) with hBfin
  have hBsum : ∑' n, (e * V n + (1 + e) * (2 * e * V n + (1 + e) * Z n)) ≤ Bfin := by
    simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, hBfin]
    gcongr
  have hBfin_lt : Bfin < ⊤ := by
    have := hDb.measure_lt_top (μ := volume)
    simp only [hBfin]
    finiteness
  -- the `Lᵖ` bounds of the correctors
  have hrpow_le : ∀ y : Tgt m, ‖y‖ ≤ ε → ‖y‖ₑ ^ q ≤ ENNReal.ofReal ε ^ q := fun y hy => by
    rw [← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hy) hq0.le
  have hsum1' : ∑' n, ∫⁻ y, ‖w n y‖ₑ ^ q ≤ ENNReal.ofReal ε ^ q * volume D := by
    calc ∑' n, ∫⁻ y, ‖w n y‖ₑ ^ q ≤ ∑' n, ENNReal.ofReal ε ^ q * V n := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [← setLIntegral_eq_of_support_subset (s := Q n) (fun y hy => by
            by_contra h; exact hy (by simp [hw0 n y h, ENNReal.zero_rpow_of_pos hq0]))]
          calc ∫⁻ y in Q n, ‖w n y‖ₑ ^ q ≤ ∫⁻ _ in Q n, ENNReal.ofReal ε ^ q :=
                lintegral_mono fun y => hrpow_le _ (hwb n y)
            _ = _ := setLIntegral_const _ _
      _ = ENNReal.ofReal ε ^ q * ∑' n, V n := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr
  have hsum1 : ∑' n, ∫⁻ y, ‖w n y‖ₑ ^ q < ⊤ :=
    hsum1'.trans_lt (ENNReal.mul_lt_top (by finiteness) hDb.measure_lt_top)
  have hα0 : ENNReal.ofReal α ≠ 0 := by simpa using hα
  have hLcoer : ∀ x ζ, ‖ζ‖ₑ ^ q ≤ (ENNReal.ofReal α)⁻¹ * L x ζ := fun x ζ => by
    calc ‖ζ‖ₑ ^ q = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * ‖ζ‖ₑ ^ q) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hα0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by gcongr; exact hR1 x ζ
  set c2 : ℝ≥0∞ := 2 ^ (q - 1) with hc2
  have hsum2' : ∀ n, ∫⁻ y, ‖fderiv ℝ (w n) y‖ₑ ^ q ≤
      c2 * ((ENNReal.ofReal α)⁻¹ * (∫⁻ y in Q n, L y (ξ (c n).1 + fderiv ℝ (w n) y)) +
        ∫⁻ y in Q n, ‖u.grad y‖ₑ ^ q) := fun n => by
    have hcompl : ∫⁻ y in (Q n)ᶜ, ‖fderiv ℝ (w n) y‖ₑ ^ q = 0 := by
      rw [lintegral_eq_zero_iff' (by fun_prop)]
      filter_upwards [(ae_restrict_iff' (hQm n).compl).2 (by
        filter_upwards [hgoff n] with y hy hyc using hy hyc)] with y hy
      show ‖fderiv ℝ (w n) y‖ₑ ^ q = 0
      rw [hy, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq0]
    rw [← lintegral_add_compl _ (hQm n), hcompl, add_zero]
    have hmeasL : Measurable fun y => (ENNReal.ofReal α)⁻¹ * L y (ξ (c n).1 + fderiv ℝ (w n) y) :=
      (hLm.comp (measurable_id.prodMk (measurable_const.add (measurable_fderiv ℝ _)))).const_mul _
    calc ∫⁻ y in Q n, ‖fderiv ℝ (w n) y‖ₑ ^ q
        ≤ ∫⁻ y in Q n, c2 * ((ENNReal.ofReal α)⁻¹ * L y (ξ (c n).1 + fderiv ℝ (w n) y) +
            ‖u.grad y‖ₑ ^ q) := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hQm n)).2 ?_)
          filter_upwards [hgradQ n] with y hy hyQ
          rw [hy hyQ]
          have htri : ‖fderiv ℝ (w n) y‖ₑ ≤ ‖ξ (c n).1 + fderiv ℝ (w n) y‖ₑ + ‖ξ (c n).1‖ₑ := by
            calc ‖fderiv ℝ (w n) y‖ₑ = ‖(ξ (c n).1 + fderiv ℝ (w n) y) - ξ (c n).1‖ₑ := by
                  rw [add_sub_cancel_left]
              _ ≤ _ := enorm_sub_le
          calc ‖fderiv ℝ (w n) y‖ₑ ^ q
              ≤ (‖ξ (c n).1 + fderiv ℝ (w n) y‖ₑ + ‖ξ (c n).1‖ₑ) ^ q :=
                ENNReal.rpow_le_rpow htri hq0.le
            _ ≤ c2 * (‖ξ (c n).1 + fderiv ℝ (w n) y‖ₑ ^ q + ‖ξ (c n).1‖ₑ ^ q) :=
                ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq1
            _ ≤ _ := by gcongr; exact hLcoer _ _
      _ = _ := by
          rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left hmeasL,
            lintegral_const_mul' _ _ (by finiteness)]
  have hsum2 : ∑' n, ∫⁻ y, ‖fderiv ℝ (w n) y‖ₑ ^ q < ⊤ := by
    calc ∑' n, ∫⁻ y, ‖fderiv ℝ (w n) y‖ₑ ^ q
        ≤ ∑' n, c2 * ((ENNReal.ofReal α)⁻¹ * (∫⁻ y in Q n, L y (ξ (c n).1 + fderiv ℝ (w n) y)) +
            ∫⁻ y in Q n, ‖u.grad y‖ₑ ^ q) := ENNReal.tsum_le_tsum hsum2'
      _ = c2 * ((ENNReal.ofReal α)⁻¹ * (∑' n, ∫⁻ y in Q n, L y (ξ (c n).1 + fderiv ℝ (w n) y)) +
            ∑' n, ∫⁻ y in Q n, ‖u.grad y‖ₑ ^ q) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ c2 * ((ENNReal.ofReal α)⁻¹ * Bfin + ∫⁻ y in D, ‖u.grad y‖ₑ ^ q) := by
          gcongr
          · exact (ENNReal.tsum_le_tsum hBn).trans hBsum
          · rw [← lintegral_iUnion hQm hcd]; exact lintegral_mono_set (iUnion_subset hQD)
      _ < ⊤ := by
          have := ENNReal.inv_ne_top.2 hα0
          exact ENNReal.mul_lt_top (by finiteness) (ENNReal.add_lt_top.2
            ⟨ENNReal.mul_lt_top this.lt_top hBfin_lt, hgradfin⟩)
  -- gluing the correctors
  have hW := W1p0.tsum_of_disjoint (p := q) (O := D) hQo hcd hQD
    (u := fun n => (w n, fderiv ℝ (w n))) hwmem hgoff hsum1 hsum2
  refine ⟨W1p.addW1p0' hDo hDb u hW, ?_, ?_⟩
  · -- `|ψ - u| = |Φ| ≤ ε`
    have hΦb : ∀ y, ‖∑' n, w n y‖ ≤ ε := fun y => by
      by_cases h : ∃ n, y ∈ Q n
      · obtain ⟨n, hn⟩ := h
        rw [tsum_cells_of_mem hcd hw0 hn]; exact hwb n y
      · push Not at h
        rw [tsum_cells_of_notMem hw0 h, norm_zero]; exact hε.le
    calc ∫⁻ x in D, ‖(W1p.addW1p0' hDo hDb u hW).toFun x - u.toFun x‖ₑ ^ q
        ≤ ∫⁻ _ in D, ENNReal.ofReal ε ^ q := by
          refine lintegral_mono fun x => ?_
          show ‖(u.toFun x + ∑' n, w n x) - u.toFun x‖ₑ ^ q ≤ _
          rw [add_sub_cancel_left]
          exact hrpow_le _ (hΦb x)
      _ = _ := setLIntegral_const _ _
  · -- the energy
    have haeD : D =ᵐ[volume] ⋃ n, Q n :=
      (ae_eq_set).2 ⟨hcov, by rw [sdiff_eq_empty.2 (iUnion_subset hQD), measure_empty]⟩
    have hind0 : ∀ k, ∀ y ∉ Q k, (Q k).indicator (fderiv ℝ (w k)) y = 0 := fun k y hy =>
      indicator_of_notMem hy _
    calc ∫⁻ x in D, L x ((W1p.addW1p0' hDo hDb u hW).grad x) = ∑' n, ∫⁻ x in Q n,
          L x (u.grad x + ∑' k, (Q k).indicator (fderiv ℝ (w k)) x) := by
          rw [setLIntegral_congr haeD, lintegral_iUnion hQm hcd]; rfl
      _ = ∑' n, ∫⁻ x in Q n, L x (ξ (c n).1 + fderiv ℝ (w n) x) := by
          refine tsum_congr fun n => setLIntegral_congr_fun_ae (hQm n) ?_
          filter_upwards [hgradQ n] with x hx hxQ
          have hΓx : ∑' k, (Q k).indicator (fderiv ℝ (w k)) x = fderiv ℝ (w n) x := by
            rw [tsum_eq_single n fun k hk => hind0 k x fun h => (hcd hk).le_bot ⟨h, hxQ⟩,
              indicator_of_mem hxQ]
          rw [hx hxQ, hΓx]
      _ ≤ ∑' n, (e * V n + (1 + e) * (2 * e * V n + (1 + e) * Z n)) :=
          ENNReal.tsum_le_tsum hBn
      _ ≤ Bfin := hBsum

end StochHomog
