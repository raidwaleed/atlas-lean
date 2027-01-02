/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import MathlibExt.Analysis.FunctionalAnalysis.BanachLimit
import MathlibExt.Analysis.FunctionalAnalysis.RosenthalL1

@[expose] public section

section
namespace MathlibExt.Analysis.FunctionalAnalysis.JosefsonNissenzweigWanted

private theorem jn_rclike_of_real
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (hInf : ¬ FiniteDimensional 𝕜 E)
    (hreal : ¬ FiniteDimensional ℝ E →
      ∃ (φ : ℕ → StrongDual ℝ E), (∀ n, ‖φ n‖ = 1) ∧
        ∀ x : E, Filter.Tendsto (fun n => (φ n) x) Filter.atTop (nhds (0 : ℝ))) :
    ∃ (φ : ℕ → StrongDual 𝕜 E), (∀ n, ‖φ n‖ = 1) ∧
      ∀ x : E, Filter.Tendsto (fun n => (φ n) x) Filter.atTop (nhds (0 : 𝕜)) := by
  obtain ⟨φ, hφnorm, hφ⟩ := hreal fun h =>
    hInf (Module.Finite.of_restrictScalars_finite ℝ 𝕜 E)
  refine ⟨fun n => (φ n).extendRCLike,
    fun n => (StrongDual.norm_extendRCLike (φ n)).trans (hφnorm n), fun x => ?_⟩
  have h : ∀ y : E, Filter.Tendsto (fun n => ((φ n y : ℝ) : 𝕜)) Filter.atTop (nhds 0) :=
    fun y => by
      simpa [Function.comp_def] using
        (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp (hφ y)
  change Filter.Tendsto (fun n => RCLike.ofReal ((φ n) x) -
    (RCLike.I : 𝕜) * RCLike.ofReal ((φ n) ((RCLike.I : 𝕜) • x))) Filter.atTop (nhds 0)
  simpa using (h x).sub ((h ((RCLike.I : 𝕜) • x)).const_mul RCLike.I)

section Real

open Filter Topology
open scoped BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem jn_of_lower_bounded_pointwise_null
    (φ : ℕ → StrongDual ℝ E) {δ : ℝ} (hδ : 0 < δ) (hlower : ∀ n, δ ≤ ‖φ n‖)
    (hnull : ∀ x : E, Tendsto (fun n => φ n x) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → StrongDual ℝ E), (∀ n, ‖ψ n‖ = 1) ∧
      ∀ x : E, Tendsto (fun n => (ψ n) x) atTop (𝓝 (0 : ℝ)) := by
  have hpos : ∀ n, 0 < ‖φ n‖ := fun n => hδ.trans_le (hlower n)
  refine ⟨fun n => ‖φ n‖⁻¹ • φ n, fun n => ?_, fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  · refine squeeze_zero_norm (a := fun n => δ⁻¹ * ‖φ n x‖) (fun n => ?_)
      (by simpa using (hnull x).norm.const_mul δ⁻¹)
    rw [smul_apply, norm_smul, norm_inv, norm_norm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlower n)) (norm_nonneg _)

/-! ### Stable blocks -/

/-- `w` is a sequence of `ℓ¹`-normalised blocks of `y`: for some `p`, some coefficients `γ i` with
`i < p` and `∑ i, |γ i| = 1`, and some pairwise distinct indices `e (n, i) ≥ n`, each `w n` is
`∑ i, γ i • y (e (n, i))`. -/
private def JnBlock (w y : ℕ → StrongDual ℝ E) : Prop :=
  ∃ (p : ℕ) (γ : Fin p → ℝ) (e : ℕ × Fin p → ℕ), ∑ i, |γ i| = 1 ∧ Function.Injective e ∧
    (∀ n i, n ≤ e (n, i)) ∧ ∀ n, w n = ∑ i, γ i • y (e (n, i))

/-- The bounds of `y` that its blocks keep: the lower `ℓ¹` constants of `y`, that is, the `c` with
`c * ∑ i ∈ s, |a i| ≤ ‖∑ i ∈ s, a i • y i‖` for all finite `s` and all `a`, and the triples
`(x, ε, n)` with `|y i x| ≤ ε` for all `i ≥ n`. -/
private def jnBounds (y : ℕ → StrongDual ℝ E) : Set ℝ × Set (E × ℝ × ℕ) :=
  ({c | ∀ (s : Finset ℕ) (a : ℕ → ℝ), c * ∑ i ∈ s, |a i| ≤ ‖∑ i ∈ s, a i • y i‖},
    {q | ∀ i, q.2.2 ≤ i → |y i q.1| ≤ q.2.1})

private theorem JnBlock.bounds_le {w y : ℕ → StrongDual ℝ E} (h : JnBlock w y) :
    jnBounds y ≤ jnBounds w := by
  obtain ⟨p, γ, e, hγ, he, hle, hw⟩ := h
  refine ⟨fun c hc s a => ?_, fun q hq n hn => ?_⟩
  · have h := hc ((s ×ˢ Finset.univ).map ⟨e, he⟩)
      (Function.extend e (fun q => a q.1 * γ q.2) 0)
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, he.extend_apply, Finset.sum_product,
      abs_mul, ← Finset.mul_sum, hγ, mul_one, mul_smul, ← Finset.smul_sum, ← hw] using h
  · rw [hw, sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, hγ, one_mul] : ∑ i, |γ i| * q.2.1 = q.2.1))
    rw [smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hq _ (hn.trans (hle n i))) (abs_nonneg _)

/-- `y` is block-stable for `δ`: every sequence `w` of blocks of `y` has a point `x` with
`δ * ‖x‖ < w n x` for infinitely many `n`. -/
private def JnBlockStable (δ : ℝ) (y : ℕ → StrongDual ℝ E) : Prop :=
  ∀ w, JnBlock w y → ∃ x : E, ∃ᶠ n in atTop, δ * ‖x‖ < w n x

/-- Either some sequence that keeps the bounds of `z` is block-stable for some `δ > 0`, or some
sequence `w` is pointwise null, that is, `w n x → 0` for every `x`, and has `c ≤ ‖w n‖` for all `n`
and all lower `ℓ¹` constants `c` of `z`. In the second case the proof takes for `w` a diagonal of
successive blocks. -/
private theorem jn_stable_block_or_pointwise_null (z : ℕ → StrongDual ℝ E) :
    (∃ (δ : ℝ) (y : ℕ → StrongDual ℝ E), 0 < δ ∧ jnBounds z ≤ jnBounds y ∧ JnBlockStable δ y) ∨
      ∃ w : ℕ → StrongDual ℝ E, (∀ c ∈ (jnBounds z).1, ∀ n, c ≤ ‖w n‖) ∧
        ∀ x : E, Tendsto (fun n => w n x) atTop (𝓝 0) := by
  refine or_iff_not_imp_left.2 fun hs => ?_
  have hs' : ∀ (q : ℕ) (y : {y // jnBounds z ≤ jnBounds y}), ∃ w : {y // jnBounds z ≤ jnBounds y},
      jnBounds y.1 ≤ jnBounds w.1 ∧ ∀ x, ∀ᶠ n in atTop, |w.1 n x| ≤ 1 / ((q : ℝ) + 1) * ‖x‖ := by
    intro q y
    have h : ¬ JnBlockStable (1 / ((q : ℝ) + 1)) y.1 :=
      fun h => hs ⟨_, y.1, by positivity, y.2, h⟩
    simp only [JnBlockStable, not_forall, not_exists, not_frequently, not_lt] at h
    obtain ⟨w, hw, h⟩ := h
    exact ⟨⟨w, y.2.trans hw.bounds_le⟩, hw.bounds_le, fun x => ((h x).and (h (-x))).mono
      fun n hn => abs_le.2 ⟨by simpa [neg_le] using hn.2, hn.1⟩⟩
  choose next hnext hsmall using hs'
  -- stage `q + 1` is a sequence of blocks of stage `q` on which stability for `1 / (q + 1)` fails
  let b : ℕ → {y // jnBounds z ≤ jnBounds y} := fun n => Nat.rec ⟨z, le_rfl⟩ next n
  have hb : Monotone fun n => jnBounds (b n).1 := monotone_nat_of_le_succ fun n => hnext n (b n)
  refine ⟨fun n => (b n).1 n, fun c hc n => by simpa using (b n).2.1 hc {n} fun _ => 1,
    fun x => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : 0 < ‖x‖ + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall q (b q) x)
  refine ⟨max (q + 1) N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs]
  have h : (x, 1 / ((q : ℝ) + 1) * ‖x‖, n) ∈ (jnBounds (b n).1).2 :=
    (hb (le_of_max_le_left hn)).2 fun i hi => hN i ((le_of_max_le_right hn).trans hi)
  refine (h n le_rfl).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hq
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_lt hq

/-! ### Rademacher sequences and Banach limits -/

/-- The `k`-th Rademacher sequence `n ↦ (-1) ^ ⌊n / 2 ^ k⌋`. -/
private def jnRademacher (k : ℕ) : ℕ →ᵇ ℝ :=
  .ofNormedAddCommGroupDiscrete (fun n => (-1) ^ (n / 2 ^ k)) 1 fun n => by simp

private theorem jn_rademacher_period (k n m : ℕ) :
    jnRademacher k (n + 2 ^ (k + 1) * m) = jnRademacher k n := by
  change (-1 : ℝ) ^ ((n + 2 ^ (k + 1) * m) / 2 ^ k) = (-1) ^ (n / 2 ^ k)
  rw [pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), pow_add, pow_mul]
  simp

/-- The `k`-th Rademacher mean of `z` over its `n`-th block of `2 ^ (k + 1)` successive terms,
counted from `n = 0`. -/
private noncomputable def jnRademacherMean (z : ℕ → StrongDual ℝ E) (k n : ℕ) : StrongDual ℝ E :=
  ∑ i : Fin (2 ^ (k + 1)), (jnRademacher k i / 2 ^ (k + 1)) • z (n * 2 ^ (k + 1) + i)

private theorem jn_rademacherMean_block (y : ℕ → StrongDual ℝ E) (k : ℕ) {g : ℕ → ℕ}
    (hg : Function.Injective g ∧ ∀ n, n ≤ g n) : JnBlock (jnRademacherMean (y ∘ g) k) y :=
  ⟨2 ^ (k + 1), fun i => jnRademacher k i / 2 ^ (k + 1), g ∘ (Nat.divModEquiv _).symm,
    by simp [jnRademacher, abs_div], hg.1.comp (Nat.divModEquiv _).symm.injective, fun n _ =>
      ((Nat.le_mul_of_pos_right n (by positivity)).trans (Nat.le_add_right _ _)).trans (hg.2 _),
    fun _ => rfl⟩

/-- For `p ≠ 0`, the reindexing that moves the `n`-th block of `p` successive indices onto the
`u n`-th one, keeping the positions inside the block. -/
private def jnWholeGroupIndex (p : ℕ) (u : ℕ → ℕ) (m : ℕ) : ℕ :=
  u (m / p) * p + m % p

private theorem jn_wholeGroupIndex_injective_le (p : ℕ) [NeZero p] {u : ℕ → ℕ} (hu : StrictMono u) :
    Function.Injective (jnWholeGroupIndex p u) ∧ ∀ m, m ≤ jnWholeGroupIndex p u m :=
  ⟨(Nat.divModEquiv p).symm.injective.comp
      ((hu.injective.prodMap Function.injective_id).comp (Nat.divModEquiv p).injective),
    fun m => (Nat.div_add_mod' m p).symm.le.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right p hu.le_apply) _)⟩

private theorem jn_block_div {p : ℕ} [NeZero p] (n : ℕ) (i : Fin p) : (n * p + i) / p = n :=
  congrArg Prod.fst ((Nat.divModEquiv p).apply_symm_apply (n, i))

private theorem jn_rademacherMean_wholeGroup (z : ℕ → StrongDual ℝ E) (k r n : ℕ) (u : ℕ → ℕ) :
    jnRademacherMean (z ∘ jnWholeGroupIndex (2 ^ (k + 1) * r) u) k n =
      jnRademacherMean z k (jnWholeGroupIndex r u n) := by
  refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg z ?_)
  rw [jnWholeGroupIndex, jnWholeGroupIndex, Nat.mod_mul, ← Nat.div_div_eq_div_mul, jn_block_div,
    Nat.mul_add_mod_of_lt i.2]
  ring

/-- If `y` is block-stable for `δ`, then for some reindexing `g` and some points `X k`, every `k`-th
Rademacher mean of `y ∘ g` over a block other than the first exceeds `δ * ‖X k‖` at `X k`. The proof
takes for `g` a diagonal of nested reindexings that move whole blocks. -/
private theorem jn_stable_diagonal {δ : ℝ} {y : ℕ → StrongDual ℝ E} (hy : JnBlockStable δ y) :
    ∃ (g : ℕ → ℕ) (X : ℕ → E),
      ∀ k n, n ≠ 0 → δ * ‖X k‖ < jnRademacherMean (y ∘ g) k n (X k) := by
  have hstep : ∀ (k : ℕ) (g : ℕ → ℕ), Function.Injective g ∧ (∀ n, n ≤ g n) →
      ∃ (x : E) (u : ℕ → ℕ), StrictMono u ∧
        ∀ n, δ * ‖x‖ < jnRademacherMean (y ∘ g) k (u n) x := fun k g hg => by
    obtain ⟨x, hx⟩ := hy _ (jn_rademacherMean_block y k hg)
    exact ⟨x, extraction_of_frequently_atTop hx⟩
  choose! X u hu hgood using hstep
  -- stage `k + 1` moves the blocks of length `2 ^ (k + 1)` of stage `k` onto the good ones
  let g : ℕ → ℕ → ℕ := fun k =>
    Nat.rec id (fun k g => g ∘ jnWholeGroupIndex (2 ^ (k + 1)) (u k g)) k
  have hg : ∀ k, Function.Injective (g k) ∧ ∀ n, n ≤ g k n := fun k => by
    induction k with
    | zero => exact ⟨Function.injective_id, fun n => le_rfl⟩
    | succ k ih =>
      have h := jn_wholeGroupIndex_injective_le (2 ^ (k + 1)) (hu k _ ih)
      exact ⟨ih.1.comp h.1, fun n => (h.2 n).trans (ih.2 _)⟩
  -- so every later stage keeps the bound on the `k`-th means
  have hmean : ∀ k d n, jnRademacherMean (y ∘ g (k + d + 1)) k n =
      jnRademacherMean (y ∘ g (k + d)) k
        (jnWholeGroupIndex (2 ^ d) (u (k + d) (g (k + d))) n) := fun k d n => by
    have h := jn_rademacherMean_wholeGroup (y ∘ g (k + d)) k (2 ^ d) n (u (k + d) (g (k + d)))
    rwa [← pow_add, add_right_comm] at h
  have hlow : ∀ k d n, δ * ‖X k (g k)‖ <
      jnRademacherMean (y ∘ g (k + d + 1)) k n (X k (g k)) := fun k d n => by
    induction d generalizing n with
    | zero =>
      rw [hmean k 0 n]
      simpa [jnWholeGroupIndex, Nat.mod_one] using hgood k _ (hg k) n
    | succ d ih =>
      rw [hmean k (d + 1) n]
      exact ih _
  -- if `n ≠ 0`, the diagonal is stage `k + log₂ n + 1` on the `n`-th block of length `2 ^ (k + 1)`
  refine ⟨fun m => g (Nat.log 2 m) m, fun k => X k (g k), fun k n hn =>
    (hlow k (Nat.log 2 n) n).trans_eq (DFunLike.congr_fun (Finset.sum_congr rfl fun i _ => ?_) _)⟩
  have hlog : Nat.log 2 (n * 2 ^ (k + 1) + i) = k + Nat.log 2 n + 1 := by
    have h1 := Nat.log_div_base_pow 2 (n * 2 ^ (k + 1) + i) (k + 1)
    have h2 : k + 1 ≤ Nat.log 2 (n * 2 ^ (k + 1) + i) := Nat.le_log_of_pow_le one_lt_two
      ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)).trans (Nat.le_add_right _ _))
    rw [jn_block_div] at h1
    omega
  simp only [Function.comp_apply, hlog]

/-- The properties of a Banach limit `L` used here: it is positive, maps the constant sequence `1`
to `1`, and is invariant under the shift. -/
private structure JnBanachLimit (L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ) : Prop where
  pos : ∀ f : ℕ →ᵇ ℝ, (∀ n, 0 ≤ f n) → 0 ≤ L f
  one : L (BoundedContinuousFunction.const ℕ 1) = 1
  shift : ∀ f g : ℕ →ᵇ ℝ, (∀ n, g n = f (n + 1)) → L f = L g

private theorem jn_banach_shift {L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ} (hL : JnBanachLimit L) (d : ℕ)
    (f g : ℕ →ᵇ ℝ) (h : ∀ n, g n = f (n + d)) : L f = L g := by
  induction d generalizing f with
  | zero => exact congrArg L (BoundedContinuousFunction.ext fun n => (h n).symm)
  | succ d ih =>
    exact (hL.shift f (f.compContinuous ⟨(· + 1), continuous_of_discreteTopology⟩)
      fun _ => rfl).trans (ih _ h)

private theorem jn_banach_rademacher_orthogonal {L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ} (hL : JnBanachLimit L)
    (i j : ℕ) : L (jnRademacher i * jnRademacher j) = if i = j then 1 else 0 := by
  obtain rfl | hij := eq_or_ne i j
  · rw [ite_eq_left rfl, ← hL.one]
    congr 1
    ext n
    simp [jnRademacher, ← mul_pow]
  wlog h : i < j generalizing i j
  · rw [mul_comm, this j i hij.symm (by omega), ite_eq_right hij, ite_eq_right hij.symm]
  rw [ite_eq_right hij, ← self_eq_neg, ← map_neg]
  refine jn_banach_shift hL (2 ^ j) _ _ fun n => ?_
  have h1 : jnRademacher i (n + 2 ^ j) = jnRademacher i n := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [pow_add]
    exact jn_rademacher_period i n (2 ^ d)
  have h2 : jnRademacher j (n + 2 ^ j) = -jnRademacher j n := by
    change (-1 : ℝ) ^ ((n + 2 ^ j) / 2 ^ j) = -(-1) ^ (n / 2 ^ j)
    rw [Nat.add_div_right _ (by positivity), pow_succ, mul_neg_one]
  simp [h1, h2]

/-- For a Banach limit `L`, the Rademacher sequences are orthonormal for `(f, g) ↦ L (f * g)`, so by
Bessel's inequality `L (jnRademacher k * f) → 0` as `k → ∞` for every bounded sequence `f`. -/
private theorem jn_banach_rademacher_tendsto_zero {L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ} (hL : JnBanachLimit L)
    (f : ℕ →ᵇ ℝ) : Tendsto (fun k => L (jnRademacher k * f)) atTop (𝓝 0) := by
  let core : PreInnerProductSpace.Core ℝ (ℕ →ᵇ ℝ) :=
    { inner := fun f g => L (f * g)
      conj_inner_symm := fun f g => congrArg L (mul_comm g f)
      re_inner_nonneg := fun f => hL.pos _ fun n => mul_self_nonneg (f n)
      add_left := fun f g h => by rw [add_mul, map_add]
      smul_left := fun f g r => by rw [smul_mul_assoc, map_smul]; rfl }
  let _ : SeminormedAddCommGroup (ℕ →ᵇ ℝ) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ core
  let _ : InnerProductSpace ℝ (ℕ →ᵇ ℝ) := .ofCore core
  have hv : Orthonormal ℝ jnRademacher :=
    orthonormal_iff_ite.2 (jn_banach_rademacher_orthogonal hL)
  have h : Tendsto (fun k => ‖L (jnRademacher k * f)‖ ^ 2) atTop (𝓝 0) :=
    (hv.inner_products_summable f).tendsto_atTop_zero
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [Real.sqrt_sq_eq_abs] using h.sqrt)

open Fin.NatCast in
/-- For a Banach limit `L`, a bounded sequence `f` and `p ≠ 0`, if the mean of `f` over every block
`n * p, …, n * p + p - 1` with `n ≠ 0` is at least `δ`, then `δ ≤ L f`. -/
private theorem jn_banach_of_block_means {L : (ℕ →ᵇ ℝ) →L[ℝ] ℝ} (hL : JnBanachLimit L)
    {p : ℕ} [NeZero p] {δ : ℝ} (f : ℕ →ᵇ ℝ)
    (hf : ∀ n, n ≠ 0 → p * δ ≤ ∑ i : Fin p, f (n * p + i)) : δ ≤ L f := by
  suffices ∀ f : ℕ →ᵇ ℝ, (∀ n, n ≠ 0 → 0 ≤ ∑ i : Fin p, f (n * p + i)) → 0 ≤ L f by
    have h := this (f - δ • BoundedContinuousFunction.const ℕ 1) fun n hn => by
      simpa using hf n hn
    rwa [map_sub, map_smul, hL.one, smul_eq_mul, mul_one, sub_nonneg] at h
  intro f hf
  -- split `f` into its restrictions to the residue classes and shift each one to the class of `0`
  let e (i : Fin p) : ℕ →ᵇ ℝ := .ofNormedAddCommGroupDiscrete
    (fun n : ℕ => if (n : Fin p) = i then 1 else 0) 1 fun n => by split_ifs <;> simp
  let S (i : Fin p) : C(ℕ, ℕ) := ⟨(· + (i + p)), continuous_of_discreteTopology⟩
  have h : L f = L (∑ i, e 0 * f.compContinuous (S i)) := calc
    L f = L (∑ i, e i * f) := congrArg L (by ext n; simp [e])
    _ = ∑ i, L (e i * f) := map_sum L _ _
    _ = ∑ i, L (e 0 * f.compContinuous (S i)) := Finset.sum_congr rfl fun i _ =>
      jn_banach_shift hL (i + p) _ _ fun n => by simp [e, S]
    _ = L (∑ i, e 0 * f.compContinuous (S i)) := (map_sum L _ _).symm
  rw [h]
  refine hL.pos _ fun n => ?_
  by_cases hn : p ∣ n
  · obtain ⟨m, rfl⟩ := hn
    refine (hf (m + 1) m.succ_ne_zero).trans_eq ?_
    simp [e, S, add_mul, mul_comm p, add_comm, add_left_comm]
  · simp [e, hn]

/-- For `z` with `‖z n‖ ≤ R` for all `n`, the continuous linear map `x ↦ (n ↦ z n x)` into the
bounded sequences. -/
private noncomputable def jnBoundedEval (z : ℕ → StrongDual ℝ E) (R : ℝ) (hz : ∀ n, ‖z n‖ ≤ R) :
    E →L[ℝ] ℕ →ᵇ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => .ofNormedAddCommGroupDiscrete (fun n => z n x) (R * ‖x‖)
        fun n => (z n).le_of_opNorm_le (hz n) x
      map_add' := fun x y => by ext n; exact map_add (z n) x y
      map_smul' := fun c x => by ext n; exact map_smul (z n) c x } R fun x =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg ((norm_nonneg _).trans (hz 0)) (norm_nonneg x))
      fun n => (z n).le_of_opNorm_le (hz n) x

/-- If `‖y n‖ ≤ R` for all `n` and `y` is block-stable for `δ > 0`, then some sequence of
functionals of norm one is pointwise null. The proof normalises
`x ↦ L (jnRademacher k * (y (g n) x)ₙ)`, of norm at least `δ`, for a Banach limit `L` and `g` from
`jn_stable_diagonal`. -/
private theorem jn_of_stable_block {δ R : ℝ} (hδ : 0 < δ) {y : ℕ → StrongDual ℝ E}
    (hR : ∀ n, ‖y n‖ ≤ R) (hy : JnBlockStable δ y) :
    ∃ (ψ : ℕ → StrongDual ℝ E), (∀ k, ‖ψ k‖ = 1) ∧
      ∀ x : E, Tendsto (fun k => (ψ k) x) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨L, hpos, hone, hshift, -⟩ := BanachLimit.banach_limit
  have hL : JnBanachLimit L := ⟨hpos, hone, hshift⟩
  obtain ⟨g, X, hX⟩ := jn_stable_diagonal hy
  let T := jnBoundedEval (y ∘ g) R fun n => hR (g n)
  refine jn_of_lower_bounded_pointwise_null
    (fun k => L.comp ((ContinuousLinearMap.mul ℝ (ℕ →ᵇ ℝ) (jnRademacher k)).comp T)) hδ
    (fun k => ?_) fun x => jn_banach_rademacher_tendsto_zero hL (T x)
  -- the `k`-th functional is at least `δ * ‖X k‖` at `X k`, by the block means
  have hXk : X k ≠ 0 := fun h => by simpa [h] using hX k 1 one_ne_zero
  refine le_of_mul_le_mul_right (le_trans ?_ ((Real.le_norm_self _).trans
    (ContinuousLinearMap.le_opNorm _ (X k)))) (norm_pos_iff.2 hXk)
  refine jn_banach_of_block_means hL (p := 2 ^ (k + 1)) (jnRademacher k * T (X k))
    fun n hn => ?_
  have h := (hX k n hn).le
  simp only [jnRademacherMean, sum_apply, smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    ← Finset.sum_div] at h
  rw [le_div_iff₀ (by positivity), mul_comm] at h
  convert h using 2
  · simp
  · rw [mul_apply, add_comm, mul_comm n, jn_rademacher_period]
    rfl

private theorem jn_real [CompleteSpace E] (hInf : ¬ FiniteDimensional ℝ E) :
    ∃ (ψ : ℕ → StrongDual ℝ E), (∀ n, ‖ψ n‖ = 1) ∧
      ∀ x : E, Tendsto (fun n => (ψ n) x) atTop (𝓝 (0 : ℝ)) := by
  have hDual : ¬ FiniteDimensional ℝ (StrongDual ℝ E) := fun _ => hInf <|
    .of_injective (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).toLinearMap
      (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).injective
  obtain ⟨R, z, hR, hzbound, hzsep⟩ := exists_seq_norm_le_one_le_norm_sub hDual
  obtain ⟨u, hu, hweak | ⟨c, hc, hlower⟩⟩ := RosenthalL1Wanted.rosenthal_l1 (𝕜 := ℝ) z
    (isBounded_iff_forall_norm_le.2 ⟨R, by rintro _ ⟨n, rfl⟩; exact hzbound n⟩)
  · -- consecutive differences of a pointwise Cauchy subsequence
    refine jn_of_lower_bounded_pointwise_null (fun n => z (u (n + 1)) - z (u n)) one_pos
      (fun n => hzsep (hu.injective.ne n.succ_ne_self))
      fun x => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hweak (NormedSpace.inclusionInDoubleDual ℝ E x) ε hε
    exact ⟨N, fun n hn => by simpa using hN (n + 1) n (hn.trans n.le_succ) hn⟩
  · have hl : c ∈ (jnBounds (z ∘ u)).1 := fun s a => by
      have h : c * (Finsupp.indicator s fun i _ => a i).sum (fun _ t => |t|) ≤
        ‖(Finsupp.indicator s fun i _ => a i).sum fun i t => t • z (u i)‖ := hlower _
      rwa [Finsupp.sum_indicator_index _ (by simp), Finsupp.sum_indicator_index _ (by simp)] at h
    obtain ⟨δ, y, hδ, hyz, hy⟩ | ⟨w, hw, hw0⟩ := jn_stable_block_or_pointwise_null (z ∘ u)
    · refine jn_of_stable_block hδ (fun n => (y n).opNorm_le_bound (one_pos.trans hR).le fun x =>
        ?_) hy
      have h : (x, R * ‖x‖, 0) ∈ (jnBounds y).2 :=
        hyz.2 fun i _ => (z (u i)).le_of_opNorm_le (hzbound _) x
      exact h n n.zero_le
    · exact jn_of_lower_bounded_pointwise_null w hc (hw c hl) hw0

end Real

/--
**Josefson–Nissenzweig theorem.** Let $E$ be an infinite-dimensional Banach space over
$\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$. Then there is a sequence $(\varphi_n)_{n \in \mathbb{N}}$
of continuous linear functionals on $E$ with $\|\varphi_n\| = 1$ for every $n$ such that
$\varphi_n(x) \to 0$ for every $x \in E$; that is, the unit sphere of the dual of $E$ contains a
weak-star null sequence.

Proof: We apply Rosenthal's `ℓ¹` dichotomy to a separated dual sequence, then use the stable-block
and Banach-limit/Rademacher route of Hagler--Johnson (1977) and Behrends (1995).

Proves `Wanted` entry `josefson_nissenzweig`.

Source: B. Josefson, Weak sequential convergence in the
dual of a Banach space does not imply norm convergence, Bull. Amer. Math. Soc. 81 (1975),
166–168, DOI 10.1090/S0002-9904-1975-13691-3; and A. Nissenzweig, w* sequential convergence,
Israel J. Math. 22 (1975), 266–272, DOI 10.1007/BF02761594, Josefson-Nissenzweig theorem;
Diestel, Sequences and Series; Lean states `RCLike` infinite-dimensional Banach case with
`‖φ n‖=1` and pointwise weak-star nullness.
-/
theorem josefson_nissenzweig
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hInf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (φ : ℕ → StrongDual 𝕜 E), (∀ n, ‖φ n‖ = 1) ∧
      ∀ x : E, Filter.Tendsto (fun n => (φ n) x) Filter.atTop (nhds (0 : 𝕜)) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  exact jn_rclike_of_real hInf jn_real

end MathlibExt.Analysis.FunctionalAnalysis.JosefsonNissenzweigWanted
end
