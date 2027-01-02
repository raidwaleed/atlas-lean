/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import MathlibExt.GroupTheory.PolynomialGrowth.Harmonic

/-!
# The random walk operator on `ℓ²` of a finitely generated group

Let `P` be a finite generating family of a group `G`, indexed by `ι`. On the Hilbert space
`ℓ²(G)` of square-summable real functions, consider `(M u)(x) = (1 / k) ∑ₛ u (x * s)`, where `k`
is the number of signed letters, and `T = (1 + M) / 2`. For nonempty `ι` these are the simple
and lazy random walk operators on the Cayley graph of `P`. Otherwise `M = 0` and `T = I / 2`.
Both are self-adjoint contractions.

The main result is that on an infinite group the lazy random walk spreads out every
square-summable function: `‖Tⁿ F‖ → 0`. The proof combines von Neumann's mean ergodic theorem
with a maximum principle showing that an infinite group carries no nonzero square-summable
harmonic function. It is used to construct the nonconstant Lipschitz harmonic functions of
B. Kleiner, *A new proof of Gromov's theorem on groups of polynomial growth*, J. Amer. Math. Soc.
23 (2010), 815–829, adapting the argument in T. Tao, "A proof of Gromov's theorem", What's new
(blog), 2010, §2.

## Main definitions

* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.rightTranslate`: right translation
  `(R_g u)(y) = u (y * g)`, a linear isometry of `ℓ²(G)`.
* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.avgOp`: the averaging operator `M`.
* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.lazyOp`: the lazy operator `T = (1 + M) / 2`.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.eq_zero_of_avgOp_eq`: on an infinite group,
  a square-summable function fixed by `M` vanishes.
* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.tendsto_norm_lazyOp_pow_sq`: on an infinite
  group, `‖Tⁿ F‖² → 0` for every `F ∈ ℓ²(G)`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk

open Group Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {G ι : Type*} [Group G]

/-- The space `ℓ²(G)` of square-summable real functions on `G`. -/
abbrev L2 (G : Type*) := lp (fun _ : G => ℝ) 2

private theorem two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

/-- The right translate `y ↦ f (y * g)` of a square-summable function is square-summable. -/
theorem memℓp_comp_mul_right (f : L2 G) (g : G) : Memℓp (fun y => f (y * g)) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  exact (Equiv.mulRight g).summable_iff.mpr ((lp.memℓp f).summable two_toReal_pos)

/-- Right translation `(R_g f)(y) = f (y * g)` as a linear isometry of `ℓ²(G)`. -/
noncomputable def rightTranslate (g : G) : L2 G →ₗᵢ[ℝ] L2 G where
  toFun f := ⟨fun y => f (y * g), memℓp_comp_mul_right f g⟩
  map_add' f f' := rfl
  map_smul' c f := rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact (Equiv.mulRight g).tsum_eq (fun y => ‖f y‖ ^ (2 : ℝ≥0∞).toReal)

/-- `(R_g f)(y) = f (y * g)`. -/
@[simp]
theorem rightTranslate_apply (g : G) (f : L2 G) (y : G) : rightTranslate g f y = f (y * g) :=
  rfl

/-- `R_{g h} = R_g ∘ R_h`. -/
theorem rightTranslate_mul (g h : G) (f : L2 G) :
    rightTranslate (g * h) f = rightTranslate g (rightTranslate h f) := by
  ext y
  simp [mul_assoc]

/-- `R_1` is the identity. -/
@[simp]
theorem rightTranslate_one (f : L2 G) : rightTranslate 1 f = f := by
  ext y
  simp

omit [Group G] in
/-- The inner product of `ℓ²(G)` is `⟪u, v⟫ = ∑' y, u y * v y`. -/
theorem inner_eq_tsum_mul (u v : L2 G) : ⟪u, v⟫ = ∑' y, u y * v y := by
  rw [lp.inner_eq_tsum]
  congr 1
  funext y
  simp [mul_comm]

/-- The adjoint of `R_g` is `R_{g⁻¹}`: `⟪R_g u, v⟫ = ⟪u, R_{g⁻¹} v⟫`. -/
theorem inner_rightTranslate_left (g : G) (u v : L2 G) :
    ⟪rightTranslate g u, v⟫ = ⟪u, rightTranslate g⁻¹ v⟫ := by
  rw [inner_eq_tsum_mul, inner_eq_tsum_mul]
  rw [← (Equiv.mulRight g).tsum_eq (fun z => u z * rightTranslate g⁻¹ v z)]
  congr 1
  funext y
  simp


section Avg

variable [Fintype ι] (P : Generators G ι)

/-- The averaging operator of the simple random walk on `ℓ²(G)`:
`(M u)(x) = (1 / k) ∑ₛ u (x * s)`, the sum over the `k = 2 |ι|` signed letters `s` of `P`
(so `M = 0` when `ι` is empty). -/
noncomputable def avgOp : L2 G →L[ℝ] L2 G :=
  (Fintype.card (ι × Bool) : ℝ)⁻¹ •
    ∑ s : ι × Bool, (rightTranslate (letter P s)).toContinuousLinearMap

/-- `M u = (1 / k) ∑ₛ R_s u`, where `k` is the number of signed letters. -/
theorem avgOp_apply' (u : L2 G) :
    avgOp P u =
      (Fintype.card (ι × Bool) : ℝ)⁻¹ • ∑ s : ι × Bool, rightTranslate (letter P s) u := by
  simp [avgOp]

/-- `(M u)(x) = (1 / k) ∑ₛ u (x * s)`, where `k` is the number of signed letters. -/
theorem avgOp_apply (u : L2 G) (x : G) :
    avgOp P u x = (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, u (x * letter P s) := by
  rw [avgOp_apply', lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, smul_eq_mul]
  rfl

/-- The averaging operator is a contraction: `‖M u‖ ≤ ‖u‖`. -/
theorem norm_avgOp_apply_le (u : L2 G) : ‖avgOp P u‖ ≤ ‖u‖ := by
  rw [avgOp_apply', norm_smul, norm_inv, Real.norm_natCast]
  refine inv_mul_le_of_le_mul₀ (Nat.cast_nonneg _) (norm_nonneg u) ((norm_sum_le _ _).trans ?_)
  simp

/-- The averaging operator is self-adjoint: `⟪M u, v⟫ = ⟪u, M v⟫`. -/
theorem inner_avgOp_left (u v : L2 G) : ⟪avgOp P u, v⟫ = ⟪u, avgOp P v⟫ := by
  rw [avgOp_apply', avgOp_apply', real_inner_smul_left, real_inner_smul_right, sum_inner,
    inner_sum]
  congr 1
  refine Fintype.sum_equiv ((Equiv.refl ι).prodCongr Bool.involutive_not.toPerm) _ _ fun s => ?_
  rw [inner_rightTranslate_left, letter_inv]
  rfl


/-- Maximum principle: a function that equals its average over the signed letters at every point
and attains its maximum is constant. -/
private theorem eq_of_forall_le_of_eq_avg (hk : 0 < Fintype.card (ι × Bool)) {v : G → ℝ}
    (hv : ∀ x, v x = (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, v (x * letter P s))
    {x₁ : G} (hmax : ∀ y, v y ≤ v x₁) (y : G) : v y = v x₁ := by
  have hk' : (Fintype.card (ι × Bool) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine IsHarmonic.eq_of_isMaxOn (P := P) (fun x => ?_) hmax y
  have h := hv x
  rw [eq_inv_mul_iff_mul_eq₀ hk'] at h
  simp only [laplacian, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- On an infinite group, the only square-summable function fixed by the averaging operator is
zero. -/
theorem eq_zero_of_avgOp_eq [Infinite G] {w : L2 G} (hw : avgOp P w = w) : w = 0 := by
  -- a square-summable function fixed by `M` is nowhere positive; apply this to `w` and `-w`
  have key {u : L2 G} (hu : avgOp P u = u) (x₀ : G) : u x₀ ≤ 0 := by
    by_contra! hpos
    have hk : 0 < Fintype.card (ι × Bool) := Nat.pos_of_ne_zero fun hk => hpos.ne' (by
      rw [← hu]
      simp [avgOp_apply, hk])
    -- the set where `u` is at least `u x₀` is finite, so `u` has a maximum
    have hfin : {x | u x₀ ≤ u x}.Finite := by
      have hev := (lp.summable_inner (𝕜 := ℝ) u u).tendsto_cofinite_zero.eventually
        (gt_mem_nhds (mul_pos hpos hpos))
      exact (Filter.eventually_cofinite.mp hev).subset fun x hx =>
        not_lt.mpr (mul_le_mul hx hx hpos.le (hpos.le.trans hx))
    obtain ⟨x₁, hx₁, hmax⟩ := Set.exists_max_image _ u hfin ⟨x₀, le_refl (u x₀)⟩
    have hconst := eq_of_forall_le_of_eq_avg P hk (v := u) (x₁ := x₁)
      (fun x => by conv_lhs => rw [← hu, avgOp_apply])
      fun y => (le_total (u x₀) (u y)).elim (hmax y) fun h => h.trans hx₁
    exact Set.infinite_univ (hfin.subset fun y _ => hx₁.trans_eq (hconst y).symm)
  ext x
  exact le_antisymm (key hw x) (by simpa using key (u := -w) (by rw [map_neg, hw]) x)


/-- The lazy random walk operator `T = (1 + M) / 2` on `ℓ²(G)`. -/
noncomputable def lazyOp : L2 G →L[ℝ] L2 G :=
  (2⁻¹ : ℝ) • (1 + avgOp P)

/-- `T u = (u + M u) / 2`. -/
theorem lazyOp_apply (u : L2 G) : lazyOp P u = (2⁻¹ : ℝ) • (u + avgOp P u) := by
  simp [lazyOp]

/-- The lazy operator is a contraction: `‖T u‖ ≤ ‖u‖`. -/
theorem norm_lazyOp_apply_le (u : L2 G) : ‖lazyOp P u‖ ≤ ‖u‖ := by
  rw [lazyOp_apply, norm_smul]
  have h1 := norm_add_le u (avgOp P u)
  have h2 := norm_avgOp_apply_le P u
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  linarith

/-- The lazy operator is self-adjoint: `⟪T u, v⟫ = ⟪u, T v⟫`. -/
theorem inner_lazyOp_left (u v : L2 G) : ⟪lazyOp P u, v⟫ = ⟪u, lazyOp P v⟫ := by
  rw [lazyOp_apply, lazyOp_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_avgOp_left]

/-- `u - T u = (u - M u) / 2`. -/
theorem sub_lazyOp_apply (u : L2 G) : u - lazyOp P u = (2⁻¹ : ℝ) • (u - avgOp P u) := by
  rw [lazyOp_apply, smul_sub, smul_add]
  module

/-- The lazy operator is positive: `0 ≤ ⟪T u, u⟫`. -/
theorem inner_lazyOp_self_nonneg (u : L2 G) : 0 ≤ ⟪lazyOp P u, u⟫ := by
  rw [lazyOp_apply, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
  have h1 := abs_real_inner_le_norm (avgOp P u) u
  have h2 := norm_avgOp_apply_le P u
  have h3 : ‖avgOp P u‖ * ‖u‖ ≤ ‖u‖ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
  have h4 : 0 ≤ ‖u‖ ^ 2 + ⟪avgOp P u, u⟫ := by linarith [(abs_le.mp h1).1]
  positivity

end Avg

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The powers of a symmetric operator are symmetric. -/
theorem inner_pow_apply_left {A : E →L[ℝ] E} (hA : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (n : ℕ)
    (u v : E) : ⟪(A ^ n) u, v⟫ = ⟪u, (A ^ n) v⟫ := by
  have h := LinearMap.IsSymmetric.pow (T := A.toLinearMap) hA n u v
  rwa [← ContinuousLinearMap.toLinearMap_pow] at h

/-- The powers of a contraction are contractions. -/
theorem norm_pow_apply_le {A : E →L[ℝ] E} (hA : ∀ u, ‖A u‖ ≤ ‖u‖) (n : ℕ) (u : E) :
    ‖(A ^ n) u‖ ≤ ‖u‖ := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (ih (A u)).trans (hA u)


/-- For a contraction `A`, the norms `‖Aⁿ u‖` are antitone in `n`. -/
theorem norm_pow_apply_le_of_le {A : E →L[ℝ] E} (hA : ∀ u, ‖A u‖ ≤ ‖u‖) {m n : ℕ} (hmn : m ≤ n)
    (u : E) : ‖(A ^ n) u‖ ≤ ‖(A ^ m) u‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add]
  exact norm_pow_apply_le hA d _

end Operator

section Decay

variable [Fintype ι] (P : Generators G ι)

private theorem avgOp_eq_of_lazyOp_sq_eq {w : L2 G} (hw : (lazyOp P ^ 2) w = w) :
    avgOp P w = w := by
  have hT : ‖lazyOp P w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_lazyOp_left]
    have h : (lazyOp P ^ 2) w = lazyOp P (lazyOp P w) := by rw [pow_two]; rfl
    rw [← h, hw]
  rw [lazyOp_apply, norm_smul, mul_pow, norm_add_sq_real] at hT
  have hm := norm_avgOp_apply_le P w
  have hi := real_inner_le_norm w (avgOp P w)
  have h2 : ‖(2⁻¹ : ℝ)‖ ^ 2 = 4⁻¹ := by norm_num
  rw [h2] at hT
  have hn : ‖w - avgOp P w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real]
    have hb := norm_nonneg (avgOp P w)
    nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hn
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this.symm

/-- On an infinite group, the lazy random walk spreads out every square-summable function:
`‖Tⁿ F‖² → 0`. This uses von Neumann's mean ergodic theorem for `T²` together with the absence
of nonzero square-summable harmonic functions. -/
theorem tendsto_norm_lazyOp_pow_sq [Infinite G] (F : L2 G) :
    Tendsto (fun n => ‖(lazyOp P ^ n) F‖ ^ 2) atTop (𝓝 0) := by
  set T := lazyOp P with hTdef
  set Q := T ^ 2 with hQdef
  have hT1 : ∀ u, ‖T u‖ ≤ ‖u‖ := norm_lazyOp_apply_le P
  have hQ : ‖Q‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      simpa using norm_pow_apply_le hT1 2 u
  have hmet := Q.tendsto_birkhoffAverage_orthogonalProjection hQ F
  have hproj : ((Q.eqLocus (1 : L2 G →L[ℝ] L2 G)).orthogonalProjectionOnto F : L2 G) = 0 := by
    set v := (Q.eqLocus (1 : L2 G →L[ℝ] L2 G)).orthogonalProjectionOnto F
    have hv : Q v = v := v.2
    exact eq_zero_of_avgOp_eq P (avgOp_eq_of_lazyOp_sq_eq P hv)
  rw [hproj] at hmet
  have hin : Tendsto (fun N => ⟪birkhoffAverage ℝ Q _root_.id N F, F⟫) atTop (𝓝 0) := by
    simpa using hmet.inner tendsto_const_nhds
  have hsymm : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫ := inner_lazyOp_left P
  have havg : ∀ N : ℕ, ⟪birkhoffAverage ℝ Q _root_.id N F, F⟫ =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ‖(T ^ j) F‖ ^ 2 := by
    intro N
    rw [birkhoffAverage, birkhoffSum, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (⇑Q)^[j] F = (T ^ j) ((T ^ j) F) := by
      rw [← FunLike.coe_pow_eq_iterate, hQdef, ← pow_mul, two_mul, pow_add]
      rfl
    rw [id, hj, inner_pow_apply_left hsymm, real_inner_self_eq_norm_sq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hin
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [havg N]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : ∀ j ∈ Finset.range N, ‖(T ^ N) F‖ ^ 2 ≤ ‖(T ^ j) F‖ ^ 2 := fun j hj => by
    have := norm_pow_apply_le_of_le hT1 (Finset.mem_range.mp hj).le F
    gcongr
  have := Finset.card_nsmul_le_sum _ _ _ hle
  rw [Finset.card_range, nsmul_eq_mul] at this
  rw [le_inv_mul_iff₀ hNpos]
  exact this

end Decay


end MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk
