import StochHomog.Slicing
import StochHomog.DensityKM
import Homogenization.LowerBound

/-!
# Proposition 3.1: the `Γ(Lᵖ(O_ε,O))`-liminf inequality

Formalization of Proposition `MainResult-Prop1` (Proposition 3.1), for a fixed realization `ω`:
under (C₁)–(C₄),
`(Γ(Lᵖ(O_ε,O))-liminf_{ε→0} I_ε)(u) ≥ ∫_O limsup_{ρ→0} liminf_{ε→0} 𝓗^ρ[W_ε;O_ε](x,∇u(x)) dx`
for all `u ∈ W^{1,p}(O;ℝᵐ)`.

The proof follows Section 4 of the paper (localization with the measures
`μ_ε = W_ε(·,∇û_ε)𝟙_{O_ε} 𝓛ᴺ`, then the slicing method of Step 2, `slicing`). Cited results:
* `CitedRellich` (Rellich–Kondrachov on `O`);
* `CitedMeasureLimit` (library `Homogenization`): weak-* compactness of bounded sequences of
  measures and the Alexandrov inequalities;
* `CitedLpDifferentiability` ([Ziemer, Theorem 3.4.2]): `ρ^{-p}⨍_{Q_ρ(x₀)}|u - u_{x₀}|ᵖ → 0` for
  a.e. `x₀`.

**On the passage to the limit `ρ → 0`.** In the paper, Alexandrov's theorem
`μ(Q_ρ(x₀)) = lim_ε μ_ε(Q_ρ(x₀))` is used for `ρ` outside a countable set `D`, which only gives
the inequality for `limsup` over `ρ ∉ D`. Here we use, for **every** small `ρ`, the upper
Alexandrov inequality `limsup_ε μ_ε(Q_ρ(x₀)) ≤ μ(Q̄_ρ(x₀))`, together with
`limsup_{ρ→0} μ(Q̄_ρ(x₀))/|Q_ρ| ≤ f(x₀)` (`limsup_closure_ratio_le`); this gives the inequality
with the `limsup` over all `ρ → 0`, as stated.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace StochHomog

open Homogenization

variable {N m : ℕ}

/-! ### Auxiliary facts on `limsup` in `[0,∞]` -/

theorem ennreal_limsup_add_le {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    limsup (fun i => u i + v i) l ≤ limsup u l + limsup v l := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin => ?_
  have hu : limsup u l ≠ ⊤ := (lt_of_le_of_lt le_self_add hfin).ne
  have hv : limsup v l ≠ ⊤ := (lt_of_le_of_lt le_add_self hfin).ne
  have hδ2 : ((δ / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hδ.ne'
  have h1 := eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu hδ2)
  have h2 := eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv hδ2)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with i hi1 hi2
  calc u i + v i ≤ (limsup u l + (δ / 2 : ℝ≥0)) + (limsup v l + (δ / 2 : ℝ≥0)) :=
        add_le_add hi1.le hi2.le
    _ = limsup u l + limsup v l + δ := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- `limsup (c₁ aᵢ + bᵢ + c₂) ≤ c₁ limsup a + limsup b + c₂` for finite `c₁`. -/
theorem ennreal_limsup_affine_le {ι : Type*} {l : Filter ι} (a b : ι → ℝ≥0∞) {c₁ : ℝ≥0∞}
    (hc₁ : c₁ ≠ ⊤) (c₂ : ℝ≥0∞) :
    limsup (fun i => c₁ * a i + b i + c₂) l ≤ c₁ * limsup a l + limsup b l + c₂ := by
  refine (ennreal_limsup_add_le _ _).trans (add_le_add ((ennreal_limsup_add_le _ _).trans ?_) ?_)
  · rw [ENNReal.limsup_const_mul_of_ne_top hc₁]
  · exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ => le_rfl)

/-- If `μ(Q_ρ(x))/|Q_ρ| → f < ∞` as `ρ → 0⁺`, then `limsup_{ρ→0⁺} μ(Q̄_ρ(x))/|Q_ρ| ≤ f`. -/
theorem limsup_closure_ratio_le [NeZero N] {μ : Measure (Sp N)} {x : Sp N} {f : ℝ≥0∞}
    (hf : f ≠ ⊤) (h : Tendsto (fun ρ => μ (cube ρ x) / volume (cube ρ x)) (𝓝[>] 0) (𝓝 f)) :
    limsup (fun ρ => μ (closure (cube ρ x)) / volume (cube ρ x)) (𝓝[>] 0) ≤ f := by
  -- for every `s > 1`, the `limsup` is at most `sᴺ f`
  have hs : ∀ s : ℝ, 1 < s →
      limsup (fun ρ => μ (closure (cube ρ x)) / volume (cube ρ x)) (𝓝[>] 0) ≤
        ENNReal.ofReal (s ^ N) * f := by
    intro s hs1
    have hs0 : 0 < s := by linarith
    have hc0 : ENNReal.ofReal (s ^ N) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hct : ENNReal.ofReal (s ^ N) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsρ : Tendsto (fun ρ : ℝ => s * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ρ : ℝ => s * ρ) (𝓝 0) (𝓝 (s * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        exact mul_pos hs0 hρ
    have hlim : Tendsto (fun ρ => ENNReal.ofReal (s ^ N) *
        (μ (cube (s * ρ) x) / volume (cube (s * ρ) x))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (s ^ N) * f)) :=
      ENNReal.Tendsto.const_mul (h.comp hsρ) (Or.inr hct)
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    have hV : volume (cube (s * ρ) x) = ENNReal.ofReal (s ^ N) * volume (cube ρ x) := by
      rw [volume_cube, volume_cube, ENNReal.ofReal_mul hs0.le, mul_pow, ENNReal.ofReal_pow hs0.le]
    have hVρ0 : volume (cube ρ x) ≠ 0 := (volume_cube_pos hρ0 x).ne'
    have hVρt : volume (cube ρ x) ≠ ⊤ := volume_cube_ne_top ρ x
    have hinv : (volume (cube ρ x))⁻¹ = ENNReal.ofReal (s ^ N) * (volume (cube (s * ρ) x))⁻¹ := by
      rw [hV, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc,
        ENNReal.mul_inv_cancel hc0 hct, one_mul]
    have hsub : closure (cube ρ x) ⊆ cube (s * ρ) x :=
      closure_cube_subset_cube hρ0 (by nlinarith) x
    show μ (closure (cube ρ x)) / volume (cube ρ x) ≤
      ENNReal.ofReal (s ^ N) * (μ (cube (s * ρ) x) / volume (cube (s * ρ) x))
    rw [div_eq_mul_inv, div_eq_mul_inv, hinv, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (measure_mono hsub)
      (by positivity)) (by positivity)
  -- let `s → 1⁺`
  have hlim1 : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ N) * f) (𝓝[>] 1) (𝓝 f) := by
    have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ N)) (𝓝[>] 1) (𝓝 1) := by
      have : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ N)) (𝓝 1) (𝓝 (ENNReal.ofReal (1 ^ N))) :=
        (ENNReal.continuous_ofReal.comp (continuous_pow N)).tendsto 1
      rw [one_pow, ENNReal.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := ENNReal.Tendsto.mul_const h1 (Or.inr hf)
    rwa [one_mul] at this
  exact ge_of_tendsto hlim1 (by filter_upwards [self_mem_nhdsWithin] with s hs1 using hs s hs1)

/-- **Cited result** ([Ziemer, Theorem 3.4.2]): `Lᵖ`-differentiability of Sobolev functions,
`lim_{ρ→0} ρ^{-p} ⨍_{Q_ρ(x₀)} |u - u_{x₀}|ᵖ = 0` for a.e. `x₀ ∈ O`, where
`u_{x₀}(x) = u(x₀) + ∇u(x₀)(x - x₀)` (the value `u(x₀)` is that of a suitable representative,
here the vector `a`). -/
def CitedLpDifferentiability (p : ℝ≥0∞) (O : Set (Sp N)) : Prop :=
  ∀ u : W1p N m p O, ∀ᵐ x₀ ∂volume, x₀ ∈ O → ∃ a : Tgt m,
    Tendsto (fun ρ => (volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀,
      ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a (u.grad x₀) x₀ y‖ₑ ^ p.toReal)
      (𝓝[>] 0) (𝓝 0)

/-- `limsup_n ∫_Q |wₙ - h|ᵖ ≤ ∫_Q |u - h|ᵖ` when `wₙ → u` in `Lᵖ(O)` and `Q ⊆ O`. -/
theorem limsup_lintegral_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {O Q : Set (Sp N)}
    (hQO : Q ⊆ O) {w : ℕ → Sp N → Tgt m} {u h : Sp N → Tgt m}
    (hw : ∀ n, AEStronglyMeasurable (w n) (volume.restrict O))
    (hu : AEStronglyMeasurable u (volume.restrict O)) (hh : AEStronglyMeasurable h (volume.restrict O))
    (hconv : Tendsto (fun n => eLpNorm (w n - u) p (volume.restrict O)) atTop (𝓝 0)) :
    limsup (fun n => ∫⁻ y in Q, ‖w n y - h y‖ₑ ^ p.toReal) atTop ≤
      ∫⁻ y in Q, ‖u y - h y‖ₑ ^ p.toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hmono : volume.restrict Q ≤ volume.restrict O := Measure.restrict_mono hQO le_rfl
  set c := eLpNorm (u - h) p (volume.restrict Q)
  have heq : ∀ g : Sp N → Tgt m, ∫⁻ y in Q, ‖g y‖ₑ ^ p.toReal =
      eLpNorm g p (volume.restrict Q) ^ p.toReal :=
    fun g => (eLpNorm_rpow_eq_lintegral hp0 hp g).symm
  have hbound : ∀ n, ∫⁻ y in Q, ‖w n y - h y‖ₑ ^ p.toReal ≤
      (eLpNorm (w n - u) p (volume.restrict O) + c) ^ p.toReal := by
    intro n
    rw [show (fun y => ‖w n y - h y‖ₑ ^ p.toReal) = fun y => ‖(w n - h) y‖ₑ ^ p.toReal from rfl,
      heq]
    refine ENNReal.rpow_le_rpow ?_ hpr
    calc eLpNorm (w n - h) p (volume.restrict Q)
        = eLpNorm ((w n - u) + (u - h)) p (volume.restrict Q) := by congr 1; abel
      _ ≤ eLpNorm (w n - u) p (volume.restrict Q) + c :=
          eLpNorm_add_le (((hw n).sub hu).mono_measure hmono) ((hu.sub hh).mono_measure hmono) hp1
      _ ≤ _ := add_le_add (eLpNorm_mono_measure _ hmono) le_rfl
  have hlim : Tendsto (fun n => (eLpNorm (w n - u) p (volume.restrict O) + c) ^ p.toReal) atTop
      (𝓝 ((0 + c) ^ p.toReal)) :=
    ((ENNReal.continuous_rpow_const).tendsto _).comp (hconv.add tendsto_const_nhds)
  rw [zero_add] at hlim
  calc limsup (fun n => ∫⁻ y in Q, ‖w n y - h y‖ₑ ^ p.toReal) atTop
      ≤ limsup (fun n => (eLpNorm (w n - u) p (volume.restrict O) + c) ^ p.toReal) atTop :=
        limsup_le_limsup (Eventually.of_forall hbound) (by isBoundedDefault) (by isBoundedDefault)
    _ = c ^ p.toReal := hlim.limsup_eq
    _ = ∫⁻ y in Q, ‖u y - h y‖ₑ ^ p.toReal := (heq (u - h)).symm

/-- **End of Step 2 of the proof of Proposition 3.1** (passage to the limit `ε → 0`, `ρ → 0`,
`ℓ → ∞`, `λ → 1`), at a point `x₀` where the density `f(x₀) = (dμ/d𝓛ᴺ)(x₀)` is finite and is the
limit of `μ(Q_ρ(x₀))/|Q_ρ(x₀)|`, and where `u` is `Lᵖ`-differentiable: here
`ûₙ = û_{εₙ} → u` in `Lᵖ(O)` and `limsup_n ∫_K W_{εₙ}(·,∇ûₙ)𝟙_{O_{εₙ}} ≤ μ(K)` for compact `K ⊆ O`
(Alexandrov). Conclusion: `f(x₀) ≥ limsup_{ρ→0} liminf_{ε→0} 𝓗^ρ[W_ε;O_ε](x₀,∇u(x₀))`, i.e. (4.13). -/
theorem pointwise_bound [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    (Oe : ℝ → Set (Sp N)) (W : ℝ → Sp N → Mat m N → ℝ≥0∞) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (εs : ℕ → ℝ) (hεs : Tendsto εs atTop (𝓝[>] 0)) (w : ℕ → W1p N m p O) (u : W1p N m p O)
    (hconv : Tendsto (fun n => eLpNorm ((w n).toFun - u.toFun) p (volume.restrict O)) atTop
      (𝓝 0))
    (μ : Measure (Sp N))
    (hcompact : ∀ Kc : Set (Sp N), IsCompact Kc → Kc ⊆ O →
      limsup (fun n => ∫⁻ y in Kc, (Oe (εs n)).indicator
        (fun y => W (εs n) y ((w n).grad y)) y) atTop ≤ μ Kc)
    {x₀ : Sp N} (hx₀ : x₀ ∈ O) (hf : μ.rnDeriv volume x₀ ≠ ⊤)
    (hdens : Tendsto (fun ρ => μ (cube ρ x₀) / volume (cube ρ x₀)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv volume x₀)))
    {a : Tgt m} (hE : Tendsto (fun ρ => (volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀,
      ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a (u.grad x₀) x₀ y‖ₑ ^ p.toReal)
      (𝓝[>] 0) (𝓝 0)) :
    HlowerLim p W Oe x₀ (u.grad x₀) ≤ μ.rnDeriv volume x₀ := by
  obtain ⟨f, hfdef⟩ : ∃ f, f = μ.rnDeriv volume x₀ := ⟨_, rfl⟩
  rw [← hfdef] at hf hdens ⊢
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hOo x₀ hx₀
  have hgood : ∀ ρ : ℝ, 0 < ρ → ρ < δ₀ → closedBall x₀ (ρ / 2) ⊆ O := fun ρ _ hρδ =>
    (closedBall_subset_ball (by linarith)).trans hball
  have hevρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀
  obtain ⟨cβ, hcβ⟩ : ∃ c, c = ENNReal.ofReal (β * (1 + ‖u.grad x₀‖ ^ p.toReal)) := ⟨_, rfl⟩
  obtain ⟨bt, hbt⟩ : ∃ c, c = ENNReal.ofReal (betaTilde p.toReal β (u.grad x₀)) := ⟨_, rfl⟩
  -- for fixed `ℓ` and `λ`
  have key : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ t ∈ Ioo (0 : ℝ) 1,
      HlowerLim p W Oe x₀ (u.grad x₀) ≤ f + (ℓ : ℝ≥0∞)⁻¹ * bt * (ENNReal.ofReal α⁻¹ * f +
        ENNReal.ofReal (1 - t ^ N)) + cβ * ENNReal.ofReal (1 - t ^ N) := by
    intro ℓ hℓ t ht
    obtain ⟨K, -, hsl⟩ := slicing (N := N) (m := m) hp hα hβ ℓ hℓ ht
    have hℓt : (ℓ : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast (by omega : ℓ ≠ 0))
    obtain ⟨τ, hτ⟩ : ∃ c, c = ENNReal.ofReal (1 - t ^ N) := ⟨_, rfl⟩
    obtain ⟨c₁, hc₁d⟩ : ∃ c, c = 1 + (ℓ : ℝ≥0∞)⁻¹ * bt * ENNReal.ofReal α⁻¹ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂d⟩ : ∃ c, c = (ℓ : ℝ≥0∞)⁻¹ * bt * ENNReal.ofReal (K ^ p.toReal) := ⟨_, rfl⟩
    obtain ⟨c₃, hc₃d⟩ : ∃ c, c = (ℓ : ℝ≥0∞)⁻¹ * bt * τ + cβ * τ := ⟨_, rfl⟩
    have hc₁ : c₁ ≠ ⊤ := by
      rw [hc₁d, hbt]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hℓt ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
    have hc₂ : c₂ ≠ ⊤ := by
      rw [hc₂d, hbt]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hℓt ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    obtain ⟨M, hMd⟩ : ∃ M : ℝ → ℝ≥0∞,
        M = fun ρ => μ (closure (cube ρ x₀)) / volume (cube ρ x₀) := ⟨_, rfl⟩
    obtain ⟨Eρ, hEρd⟩ : ∃ E : ℝ → ℝ≥0∞, E = fun ρ => (volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀,
        ENNReal.ofReal (ρ⁻¹ ^ p.toReal) * ‖u.toFun y - affX a (u.grad x₀) x₀ y‖ₑ ^ p.toReal :=
      ⟨_, rfl⟩
    -- the passage to the limit `ε → 0`, for every small `ρ`
    have hρbound : ∀ ρ ∈ Ioo (0 : ℝ) δ₀,
        liminf (fun ε => Hrho p (W ε) (Oe ε) ρ x₀ (u.grad x₀)) (𝓝[>] 0) ≤
          c₁ * M ρ + c₂ * Eρ ρ + c₃ := by
      rintro ρ ⟨hρ, hρδ⟩
      have hQ := hgood ρ hρ hρδ
      have hV0 : volume (cube ρ x₀) ≠ 0 := (volume_cube_pos hρ x₀).ne'
      have hVi : (volume (cube ρ x₀))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
      have hcubeO : cube ρ x₀ ⊆ O := fun y hy => hQ (by
        rw [cube_eq_ball hρ] at hy; exact ball_subset_closedBall hy)
      obtain ⟨g, hgd⟩ : ∃ g : ℕ → Sp N → ℝ≥0∞, g = fun n y =>
          (Oe (εs n)).indicator (fun y => W (εs n) y ((w n).grad y)) y := ⟨_, rfl⟩
      obtain ⟨An, hAnd⟩ : ∃ A : ℕ → ℝ≥0∞,
          A = fun n => (volume (cube ρ x₀))⁻¹ * ∫⁻ y in cube ρ x₀, g n y := ⟨_, rfl⟩
      obtain ⟨En, hEnd⟩ : ∃ E : ℕ → ℝ≥0∞, E = fun n => (volume (cube ρ x₀))⁻¹ *
          ∫⁻ y in cube ρ x₀, ENNReal.ofReal (ρ⁻¹ ^ p.toReal) *
            ‖(w n).toFun y - affX a (u.grad x₀) x₀ y‖ₑ ^ p.toReal := ⟨_, rfl⟩
      have hn : ∀ n, Hrho p (W (εs n)) (Oe (εs n)) ρ x₀ (u.grad x₀) ≤
          c₁ * An n + c₂ * En n + c₃ := by
        intro n
        have h := hsl O hOo hOb (w n) (Oe (εs n)) (W (εs n)) (hC3 _) (hC4 _) ρ hρ x₀ hQ a
          (u.grad x₀)
        rw [← hbt, ← hcβ, ← hτ] at h
        refine h.trans (le_of_eq ?_)
        rw [hAnd, hEnd, hgd, hc₁d, hc₂d, hc₃d]
        ring
      -- `limsup_n Aₙ ≤ μ(Q̄_ρ)/|Q_ρ|` (Alexandrov)
      have hA : limsup An atTop ≤ M ρ := by
        rw [hAnd, ENNReal.limsup_const_mul_of_ne_top hVi, hMd]
        have hcl : closure (cube ρ x₀) = closedBall x₀ (ρ / 2) := by
          rw [cube_eq_ball hρ, closure_ball x₀ (by positivity)]
        have hsubB : cube ρ x₀ ⊆ closedBall x₀ (ρ / 2) := by
          rw [cube_eq_ball hρ]; exact ball_subset_closedBall
        have hc := hcompact _ (isCompact_closedBall x₀ (ρ / 2)) hQ
        have h1 : limsup (fun n => ∫⁻ y in cube ρ x₀, g n y) atTop ≤
            μ (closure (cube ρ x₀)) := by
          rw [hcl]
          refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_)
            (by isBoundedDefault) (by isBoundedDefault)) hc
          rw [hgd]
          exact lintegral_mono_set hsubB
        calc (volume (cube ρ x₀))⁻¹ * limsup (fun n => ∫⁻ y in cube ρ x₀, g n y) atTop
            ≤ (volume (cube ρ x₀))⁻¹ * μ (closure (cube ρ x₀)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = μ (closure (cube ρ x₀)) / volume (cube ρ x₀) := by rw [div_eq_mul_inv, mul_comm]
      -- `limsup_n Eₙ ≤ ρ^{-p}⨍_{Q_ρ}|u - u_{x₀}|ᵖ`
      have hEn : limsup En atTop ≤ Eρ ρ := by
        rw [hEnd, hEρd]
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [ENNReal.limsup_const_mul_of_ne_top hVi,
          ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        exact limsup_lintegral_rpow_le hp hcubeO (fun n => (w n).memLp.1) u.memLp.1
          (lipschitzWith_affineMap a (u.grad x₀) x₀).continuous.aestronglyMeasurable hconv
      calc liminf (fun ε => Hrho p (W ε) (Oe ε) ρ x₀ (u.grad x₀)) (𝓝[>] 0)
          ≤ liminf (fun n => Hrho p (W (εs n)) (Oe (εs n)) ρ x₀ (u.grad x₀)) atTop :=
            hεs.liminf_le_liminf_comp (by isBoundedDefault) (by isBoundedDefault)
        _ ≤ limsup (fun n => Hrho p (W (εs n)) (Oe (εs n)) ρ x₀ (u.grad x₀)) atTop :=
            liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
        _ ≤ limsup (fun n => c₁ * An n + c₂ * En n + c₃) atTop :=
            limsup_le_limsup (Eventually.of_forall hn) (by isBoundedDefault) (by isBoundedDefault)
        _ ≤ c₁ * limsup An atTop + limsup (fun n => c₂ * En n) atTop + c₃ :=
            ennreal_limsup_affine_le _ _ hc₁ _
        _ = c₁ * limsup An atTop + c₂ * limsup En atTop + c₃ := by
            rw [ENNReal.limsup_const_mul_of_ne_top hc₂]
        _ ≤ c₁ * M ρ + c₂ * Eρ ρ + c₃ := by gcongr
    -- the passage to the limit `ρ → 0`
    have hM : limsup M (𝓝[>] 0) ≤ f := by rw [hMd]; exact limsup_closure_ratio_le hf hdens
    have hE0 : limsup Eρ (𝓝[>] 0) = 0 := by rw [hEρd]; exact hE.limsup_eq
    calc HlowerLim p W Oe x₀ (u.grad x₀)
        ≤ limsup (fun ρ => c₁ * M ρ + c₂ * Eρ ρ + c₃) (𝓝[>] 0) :=
          limsup_le_limsup (hevρ.mono fun ρ hρ => hρbound ρ hρ) (by isBoundedDefault)
            (by isBoundedDefault)
      _ ≤ c₁ * limsup M (𝓝[>] 0) + limsup (fun ρ => c₂ * Eρ ρ) (𝓝[>] 0) + c₃ :=
          ennreal_limsup_affine_le _ _ hc₁ _
      _ = c₁ * limsup M (𝓝[>] 0) + c₃ := by
          rw [ENNReal.limsup_const_mul_of_ne_top hc₂, hE0, mul_zero, add_zero]
      _ ≤ c₁ * f + c₃ := by gcongr
      _ = _ := by rw [hc₁d, hc₃d, hτ]; ring
  -- `ℓ → ∞` and `λ → 1`
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ2 : (0 : ℝ≥0∞) < (δ / 2 : ℝ≥0) := ENNReal.coe_pos.2 (half_pos hδ)
  -- choice of `λ`
  have htlim : Tendsto (fun t : ℝ => cβ * ENNReal.ofReal (1 - t ^ N)) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (1 - t ^ N)) (𝓝 1)
        (𝓝 (ENNReal.ofReal (1 - 1 ^ N))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.sub (continuous_pow N))).tendsto 1
    rw [one_pow, sub_self, ENNReal.ofReal_zero] at h1
    have hcβt : cβ ≠ ⊤ := by rw [hcβ]; exact ENNReal.ofReal_ne_top
    have := ENNReal.Tendsto.const_mul (a := cβ)
      (h1.mono_left (nhdsWithin_le_nhds (s := Iio 1))) (Or.inr hcβt)
    rwa [mul_zero] at this
  obtain ⟨t, htδ, ht⟩ := ((htlim.eventually (gt_mem_nhds hδ2)).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  -- choice of `ℓ`
  have hX : bt * (ENNReal.ofReal α⁻¹ * f + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (by rw [hbt]; exact ENNReal.ofReal_ne_top) (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, ENNReal.one_ne_top⟩)
  have hℓlim : Tendsto (fun ℓ : ℕ => (ℓ : ℝ≥0∞)⁻¹ * (bt * (ENNReal.ofReal α⁻¹ * f + 1))) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hX)
    rwa [zero_mul] at this
  obtain ⟨ℓ, hℓδ, hℓ⟩ := ((hℓlim.eventually (gt_mem_nhds hδ2)).and
    (eventually_ge_atTop 1)).exists
  have hτ1 : ENNReal.ofReal (1 - t ^ N) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]; have := pow_nonneg ht.1.le N; linarith
  calc HlowerLim p W Oe x₀ (u.grad x₀)
      ≤ f + (ℓ : ℝ≥0∞)⁻¹ * bt * (ENNReal.ofReal α⁻¹ * f + ENNReal.ofReal (1 - t ^ N)) +
          cβ * ENNReal.ofReal (1 - t ^ N) := key ℓ hℓ t ht
    _ ≤ f + (ℓ : ℝ≥0∞)⁻¹ * (bt * (ENNReal.ofReal α⁻¹ * f + 1)) +
          cβ * ENNReal.ofReal (1 - t ^ N) := by
        rw [mul_assoc]; gcongr
    _ ≤ f + ((δ / 2 : ℝ≥0) : ℝ≥0∞) + ((δ / 2 : ℝ≥0) : ℝ≥0∞) := by
        exact add_le_add (add_le_add le_rfl hℓδ.le) htδ.le
    _ = f + δ := by rw [add_assoc, ← ENNReal.coe_add, add_halves]

/-- The measurability of `W_ε(ω,·,·)` used in the proofs (property (M) of Remark 3.4): for every Borel
`g : ℝᴺ → 𝕄`, `x ↦ W(x, g(x))` is Lebesgue measurable. It holds for Borel integrands
(`measurableEnough_of_measurable`) and, by Corollary A.15(a), for `𝒵W_ε`. -/
def MeasurableEnough (L : Sp N → Mat m N → ℝ≥0∞) : Prop :=
  ∀ g : Sp N → Mat m N, Measurable g → NullMeasurable (fun x => L x (g x)) volume

theorem measurableEnough_of_measurable {L : Sp N → Mat m N → ℝ≥0∞}
    (hL : Measurable (Function.uncurry L)) : MeasurableEnough L :=
  fun _ hg => (hL.comp (measurable_id.prodMk hg)).nullMeasurable

theorem MeasurableEnough.aemeasurable_comp {L : Sp N → Mat m N → ℝ≥0∞} (hL : MeasurableEnough L)
    {O : Set (Sp N)} {G : Sp N → Mat m N} (hG : AEStronglyMeasurable G (volume.restrict O)) :
    AEMeasurable (fun x => L x (G x)) (volume.restrict O) := by
  have h1 : AEMeasurable (fun x => L x (hG.mk G x)) (volume.restrict O) :=
    ((hL _ hG.stronglyMeasurable_mk.measurable).aemeasurable).mono_measure
      Measure.restrict_le_self
  exact h1.congr (hG.ae_eq_mk.mono fun x hx => by simp only [hx])

/-- `‖∇v‖_{Lᵖ(V)} ≤ (E/α)^{1/p}` when `α ∫_V |∇v|ᵖ ≤ E`. -/
theorem eLpNorm_le_of_lintegral_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {V : Set (Sp N)}
    {g : Sp N → Mat m N} {α : ℝ} (hα : 0 < α) {E : ℝ≥0∞}
    (h : ENNReal.ofReal α * ∫⁻ x in V, ‖g x‖ₑ ^ p.toReal ≤ E) :
    eLpNorm g p (volume.restrict V) ≤ (ENNReal.ofReal α⁻¹ * E) ^ (1 / p.toReal) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have h1 : ∫⁻ x in V, ‖g x‖ₑ ^ p.toReal ≤ ENNReal.ofReal α⁻¹ * E := by
    calc ∫⁻ x in V, ‖g x‖ₑ ^ p.toReal
        = ENNReal.ofReal α⁻¹ * (ENNReal.ofReal α * ∫⁻ x in V, ‖g x‖ₑ ^ p.toReal) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le), inv_mul_cancel₀ hα.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  exact ENNReal.rpow_le_rpow h1 (by positivity)

/-- **Proof of Proposition 3.1 along a sequence** (beginning of the proof and Step 1): if
`εₙ → 0⁺`, `uₙ → u` in `Lᵖ(O_{εₙ},O)` and `I_{εₙ}(uₙ) → L`, with uniform bounds, then
`∫_O limsup_{ρ→0} liminf_{ε→0} 𝓗^ρ[W_ε;O_ε](x,∇u(x)) dx ≤ L`. -/
theorem lowerBound_seq [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hD : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, MeasurableEnough (W ε))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (u : W1p N m p O) (εs : ℕ → ℝ) (hεs : Tendsto εs atTop (𝓝[>] 0)) (hεpos : ∀ n, 0 < εs n)
    (vs : ∀ n, W1p N m p (Oe (εs n)))
    (hvconv : Tendsto (fun n => eLpNorm ((vs n).toFun - u.toFun) p
      (volume.restrict (Oe (εs n)))) atTop (𝓝 0))
    (hvb : ∀ n, eLpNorm ((vs n).toFun - u.toFun) p (volume.restrict (Oe (εs n))) ≤ 1)
    {L E : ℝ≥0∞} (hEt : E < ⊤) (hIb : ∀ n, intEnergy W Oe (εs n) (vs n) ≤ E)
    (hI : Tendsto (fun n => intEnergy W Oe (εs n) (vs n)) atTop (𝓝 L)) :
    ∫⁻ x in O, HlowerLim p W Oe x (u.grad x) ≤ L := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hOeb : ∀ ε, Bornology.IsBounded (Oe ε) := fun ε => hOb.subset (hsub ε)
  -- the extensions `ûₙ = P_{εₙ}(uₙ)`
  obtain ⟨C, -, c, -, hP⟩ := hC2
  choose P hP using fun n => hP (εs n) (hεpos n)
  have hext : ∀ n, IsExtension C (P n) := fun n => (hP n).1
  obtain ⟨û, hûd⟩ : ∃ û : ℕ → W1p N m p O, û = fun n => P n (vs n) := ⟨_, rfl⟩
  -- bounds (4.5) and (4.7)
  have hgradv : ∀ n, eLpNorm (vs n).grad p (volume.restrict (Oe (εs n))) ≤
      (ENNReal.ofReal α⁻¹ * E) ^ (1 / p.toReal) := by
    intro n
    refine eLpNorm_le_of_lintegral_le hp0 hp hα ?_
    calc ENNReal.ofReal α * ∫⁻ x in Oe (εs n), ‖(vs n).grad x‖ₑ ^ p.toReal
        = ∫⁻ x in Oe (εs n), ENNReal.ofReal α * ‖(vs n).grad x‖ₑ ^ p.toReal :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ intEnergy W Oe (εs n) (vs n) := lintegral_mono fun x => hC3 _ _ _
      _ ≤ E := hIb n
  have hfunv : ∀ n, eLpNorm (vs n).toFun p (volume.restrict (Oe (εs n))) ≤
      1 + eLpNorm u.toFun p (volume.restrict O) := by
    intro n
    have hmono : volume.restrict (Oe (εs n)) ≤ volume.restrict O :=
      Measure.restrict_mono (hsub _) le_rfl
    calc eLpNorm (vs n).toFun p (volume.restrict (Oe (εs n)))
        = eLpNorm (((vs n).toFun - u.toFun) + u.toFun) p (volume.restrict (Oe (εs n))) := by
          congr 1; abel
      _ ≤ eLpNorm ((vs n).toFun - u.toFun) p (volume.restrict (Oe (εs n))) +
          eLpNorm u.toFun p (volume.restrict (Oe (εs n))) :=
          eLpNorm_add_le ((vs n).memLp.1.sub (u.memLp.1.mono_measure hmono))
            (u.memLp.1.mono_measure hmono) hp1
      _ ≤ _ := add_le_add (hvb n) (eLpNorm_mono_measure _ hmono)
  set M₀ : ℝ≥0∞ := max (C * (1 + eLpNorm u.toFun p (volume.restrict O)))
    (C * (ENNReal.ofReal α⁻¹ * E) ^ (1 / p.toReal))
  have hM₀ : M₀ < ⊤ := by
    refine max_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, u.memLp.2⟩))
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt.ne)))
  have hûbd : ∀ n, eLpNorm (û n).toFun p (volume.restrict O) ≤ M₀ ∧
      eLpNorm (û n).grad p (volume.restrict O) ≤ M₀ := by
    intro n
    rw [hûd]
    exact ⟨((hext n).bound (vs n)).trans ((mul_le_mul_of_nonneg_left (hfunv n)
        (by positivity)).trans (le_max_left _ _)),
      ((hext n).bound_grad (vs n)).trans ((mul_le_mul_of_nonneg_left (hgradv n)
        (by positivity)).trans (le_max_right _ _))⟩
  -- Rellich: `û_{φ₁(n)} → ŵ` in `Lᵖ(O)`
  obtain ⟨φ₁, hφ₁, ŵ, hŵ⟩ := hR û ⟨M₀, hM₀, hûbd⟩
  -- `u_{φ₁(n)} → ŵ` in `Lᵖ(O_ε,O)`, hence `ŵ = u` (Lemma 2.5)
  have hεφ₁ : Tendsto (fun n => εs (φ₁ n)) atTop (𝓝[>] 0) := hεs.comp hφ₁.tendsto_atTop
  have hvŵ : Tendsto (fun n => eLpNorm ((vs (φ₁ n)).toFun - ŵ.toFun) p
      (volume.restrict (Oe (εs (φ₁ n))))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hŵ (fun _ => bot_le)
      (fun n => ?_)
    have heq : ((vs (φ₁ n)).toFun - ŵ.toFun) =ᵐ[volume.restrict (Oe (εs (φ₁ n)))]
        ((û (φ₁ n)).toFun - ŵ.toFun) := by
      rw [hûd]
      filter_upwards [(hext (φ₁ n)).eq_on (vs (φ₁ n))] with x hx
      simp only [Pi.sub_apply, hx]
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (hsub _) le_rfl)
  have hŵu : ŵ.toFun =ᵐ[volume.restrict O] u.toFun :=
    lpLimit_unique' hp1 hp hsub hD hεφ₁ (fun n => (vs (φ₁ n)).memLp.1) ŵ.memLp u.memLp hvŵ
      (hvconv.comp hφ₁.tendsto_atTop)
  have hconvu : Tendsto (fun n => eLpNorm ((û (φ₁ n)).toFun - u.toFun) p (volume.restrict O))
      atTop (𝓝 0) := by
    refine hŵ.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hŵu] with x hx
    simp only [Pi.sub_apply, hx]
  -- Step 1: the measures `μ_ε = W_ε(·,∇û_ε)𝟙_{O_ε}𝓛ᴺ`
  obtain ⟨gf, hgfd⟩ : ∃ gf : ℕ → Sp N → ℝ≥0∞, gf = fun n y =>
      (Oe (εs (φ₁ n))).indicator (fun y => W (εs (φ₁ n)) y ((û (φ₁ n)).grad y)) y := ⟨_, rfl⟩
  have hgfm : ∀ n, AEMeasurable (gf n) (volume.restrict O) := by
    intro n
    rw [hgfd]
    refine AEMeasurable.indicator ?_ (hOeo _).measurableSet
    exact (hWm _).aemeasurable_comp (û (φ₁ n)).memLp_grad.1
  have hgfint : ∀ n, ∫⁻ y in O, gf n y = intEnergy W Oe (εs (φ₁ n)) (vs (φ₁ n)) := by
    intro n
    rw [hgfd]
    simp only
    rw [lintegral_indicator (hOeo _).measurableSet, Measure.restrict_restrict (hOeo _).measurableSet,
      inter_eq_left.2 (hsub _)]
    unfold intEnergy
    refine lintegral_congr_ae ?_
    have hg := IsExtension.grad_ae_eq (hOeo _) (hOeb _) (hsub _) (hext (φ₁ n)) (vs (φ₁ n))
    rw [hûd]
    filter_upwards [hg] with x hx
    rw [hx]
  obtain ⟨φ₂, μ, hφ₂, hμfin, -, hopen, hcompact⟩ := hML O hOo hOb gf hgfm
    ⟨E, hEt, fun n => (hgfint n).le.trans (hIb _)⟩
  -- `μ(O) ≤ L`
  have hIφ : Tendsto (fun n => ∫⁻ y in O, gf (φ₂ n) y) atTop (𝓝 L) := by
    simp_rw [hgfint]
    exact hI.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hμO : μ O ≤ L := (hopen O hOo le_rfl).trans_eq hIφ.liminf_eq
  -- `∫_O f ≤ μ(O)`
  have hfO : ∫⁻ x in O, μ.rnDeriv volume x ≤ μ O := rnDeriv_lintegral_le_measure hOo.measurableSet
  refine le_trans ?_ (hfO.trans hμO)
  -- the pointwise inequality (4.13) at a.e. `x₀ ∈ O`
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' hOo.measurableSet]
  have hfin : ∀ᵐ x ∂volume, μ.rnDeriv volume x < ⊤ :=
    ae_lt_top (Measure.measurable_rnDeriv μ volume) (Measure.lintegral_rnDeriv_lt_top μ volume).ne
  filter_upwards [hfin, ae_tendsto_measure_ratio_cube_rnDeriv (μ := μ), hZ u] with x₀ hx₀f hx₀d
    hx₀Z hx₀
  obtain ⟨a, ha⟩ := hx₀Z hx₀
  refine pointwise_bound hp hOo hOb Oe W hα hβ hC3 hC4 (fun n => εs (φ₁ (φ₂ n)))
    (hεφ₁.comp hφ₂.tendsto_atTop) (fun n => û (φ₁ (φ₂ n))) u (hconvu.comp hφ₂.tendsto_atTop) μ
    ?_ hx₀ hx₀f.ne hx₀d ha
  intro Kc hKc hKcO
  have := hcompact Kc hKc hKcO
  rw [hgfd] at this
  exact this

/-- **Proposition 3.1** (`MainResult-Prop1`), for a fixed realization `ω` at which (C₁)–(C₄) hold:
`(Γ(Lᵖ(O_ε,O))-liminf_{ε→0} I_ε)(u) ≥ ∫_O limsup_{ρ→0} liminf_{ε→0} 𝓗^ρ[W_ε;O_ε](x,∇u(x)) dx`
for all `u ∈ W^{1,p}(O;ℝᵐ)`, where `I_ε(u) = ∫_{O_ε} W_ε(x,∇u(x)) dx`. -/
theorem gammaLiminf_ge [NeZero N] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {O : Set (Sp N)} (hOo : IsOpen O) (hOb : Bornology.IsBounded O)
    {Oe : ℝ → Set (Sp N)} (hOeo : ∀ ε, IsOpen (Oe ε)) (hsub : ∀ ε, Oe ε ⊆ O)
    {ϱ : ℝ} (hC1 : HasDensity O Oe ϱ) (hC2 : HasLocalExtension (m := m) p O Oe hsub)
    (hR : CitedRellich (m := m) p O) (hML : CitedMeasureLimit N)
    (hZ : CitedLpDifferentiability (m := m) p O)
    (W : ℝ → Sp N → Mat m N → ℝ≥0∞) (hWm : ∀ ε, MeasurableEnough (W ε))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hC3 : ∀ ε x ξ, ENNReal.ofReal α * ‖ξ‖ₑ ^ p.toReal ≤ W ε x ξ)
    (hC4 : ∀ ε x ξ, W ε x ξ ≤ ENNReal.ofReal β * (1 + ‖ξ‖ₑ ^ p.toReal))
    (u : W1p N m p O) :
    ∫⁻ x in O, HlowerLim p W Oe x (u.grad x) ≤ GammaLiminfOe (intEnergy W Oe) u := by
  refine le_iInf₂ fun v hv => ?_
  set L := liminf (fun ε => intEnergy W Oe ε (v ε)) (𝓝[>] 0)
  rcases eq_top_or_lt_top L with hL | hL
  · rw [hL]; exact le_top
  obtain ⟨e, he, hIe⟩ := exists_sequence_tendsto_liminf (fun ε => intEnergy W Oe ε (v ε))
  have hve : Tendsto (fun n => eLpNorm ((v (e n)).toFun - u.toFun) p
      (volume.restrict (Oe (e n)))) atTop (𝓝 0) := hv.comp he
  -- drop finitely many terms
  have hev : ∀ᶠ n in atTop, 0 < e n ∧
      eLpNorm ((v (e n)).toFun - u.toFun) p (volume.restrict (Oe (e n))) ≤ 1 ∧
      intEnergy W Oe (e n) (v (e n)) ≤ L + 1 :=
    (he.eventually self_mem_nhdsWithin).and ((hve.eventually (ge_mem_nhds zero_lt_one)).and
      (hIe.eventually (ge_mem_nhds (ENNReal.lt_add_right hL.ne one_ne_zero))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hshift : ∀ {g : ℕ → ℝ≥0∞} {c : ℝ≥0∞}, Tendsto g atTop (𝓝 c) →
      Tendsto (fun n => g (n + N₀)) atTop (𝓝 c) := fun h => h.comp (tendsto_add_atTop_nat N₀)
  exact lowerBound_seq hp hOo hOb hOeo hsub hC1 hC2 hR hML hZ W hWm hα hβ hC3 hC4 u
    (fun n => e (n + N₀)) (he.comp (tendsto_add_atTop_nat N₀)) (fun n => (hN₀ _ (by omega)).1)
    (fun n => v (e (n + N₀))) (hshift hve) (fun n => (hN₀ _ (by omega)).2.1)
    (ENNReal.add_lt_top.2 ⟨hL, ENNReal.one_lt_top⟩) (fun n => (hN₀ _ (by omega)).2.2)
    (hshift hIe)

end StochHomog
