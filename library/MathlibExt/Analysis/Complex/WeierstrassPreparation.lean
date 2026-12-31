/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

open scoped BoundedContinuousFunction Topology

/-!
# Weierstrass preparation theorem in `E × ℂ`

Let `E` be a finite-dimensional complex normed space and let `f : E × ℂ → ℂ` be analytic at `0`,
with `f (0, w) = w ^ d * g w` for `w` near `0`, where `g` is analytic at `0` and `g 0 ≠ 0`. Then
`f` is, near `0`, the product of a function that is analytic and nonzero at `0` and a monic
polynomial of degree `d` in the last variable, whose lower coefficients are functions on `E` that
are analytic at `0` and vanish there.

The proof is a division by `f`, carried out by inverting an operator that is analytic in `z`.
Dividing by `g`, we may assume that `f (0, w) = w ^ d` for `w` near `0`. On the Banach space of
bounded sequences, let `S` and `B` be the right and left shifts, scaled so that `S` is small and
`B S = 1`, and let `e` be the term of index `0`. A sequence stands for a power series in `w`, whose
value at a small `w` is given by the functional `e (1 - w B)⁻¹`. Then `S` is multiplication by `w`,
and multiplication by `f (z, ·)` is an operator `M z = f (z, S)` that is analytic in `z` at `0`. The
operator `T z = 1 + (M z - M 0) B ^ d` is the identity at `z = 0`, so it is invertible for `z` near
`0`, and its inverse is analytic in `z` at `0`. Let `x z` be the solution of `T z (x z) = S ^ d v`,
where `v` is the sequence `1, 0, 0, …`. Evaluated at `w`, this equation reads
`w ^ d = r z w + f (z, w) * q (z, w)`, where the first `d` terms of `x z` give the coefficients of
the polynomial `r z` and the other terms give `q (z, ·)`. Since `q (0, 0) = 1`, the first factor is
`g / q`. The argument does not use that `E` is finite-dimensional.
-/

namespace MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

/-- Let `S` be a continuous linear operator on a complex normed space, `φ` a continuous linear
functional and `c` a scalar with `φ ∘ S = c φ`. Then `φ (S ^ k u) = c ^ k φ u` for all `k` and
`u`. -/
private theorem wprep_eigen_pow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S : V →L[ℂ] V} {φ : V →L[ℂ] ℂ} {c : ℂ} (h : φ ∘L S = c • φ) (k : ℕ) (u : V) :
    φ ((S ^ k) u) = c ^ k * φ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, show φ (S _) = c * φ _ from congr($h _), ih, pow_succ',
      mul_assoc]

/-- **Evaluation at an operator in the last variable.** Let `E` be a complex normed space, let
`f : E × ℂ → ℂ` be analytic at `0`, and let `S` be a continuous linear operator of norm at most `1`
on a complex Banach space `V`. Then there are a scalar `ρ ≠ 0` and an operator-valued function `M`
on `E`, analytic at `0`, that plays the role of `z ↦ f (z, ρ S)`: for all `(z, w)` near `0` and
every continuous linear functional `φ` on `V` with `φ ∘ (ρ S) = w φ`, `φ ∘ M z = f (z, w) φ`. -/
private theorem wprep_exists_operator {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {f : E × ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) {S : V →L[ℂ] V} (hS : ‖S‖ ≤ 1) :
    ∃ ρ : ℂ, ρ ≠ 0 ∧ ∃ M : E → V →L[ℂ] V, AnalyticAt ℂ M 0 ∧ ∀ᶠ y in 𝓝 (0 : E × ℂ),
      ∀ φ : V →L[ℂ] ℂ, φ ∘L (ρ • S) = y.2 • φ → φ ∘L M y.1 = f y • φ := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨C, b, -, hb, hC⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  -- `Q n` expands `p n` along `(z, w) = (z, 0) + (0, w)` in every argument, with a factor `S` for
  -- each `(0, w)`.
  let P : E × ℂ →L[ℂ] E × ℂ := .inl ℂ E ℂ ∘L .fst ℂ E ℂ
  let R : E × ℂ →L[ℂ] E × ℂ := .inr ℂ E ℂ ∘L .snd ℂ E ℂ
  let A (n : ℕ) (t : Finset (Fin n)) : (E × ℂ) [×n]→L[ℂ] (V →L[ℂ] V) :=
    ((p n).compContinuousLinearMap (t.piecewise (fun _ => R) fun _ => P)).smulRight (S ^ t.card)
  let Q : FormalMultilinearSeries ℂ (E × ℂ) (V →L[ℂ] V) := fun n => ∑ t, A n t
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by simp [P, Prod.norm_def]
  have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun y => by simp [R, Prod.norm_def]
  have hSk (k : ℕ) : ‖S ^ k‖ ≤ 1 := by
    induction k with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans ih)
  have hA (n : ℕ) (t : Finset (Fin n)) : ‖A n t‖ ≤ ‖p n‖ := by
    rw [ContinuousMultilinearMap.norm_smulRight]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hSk _)).trans
      (((p n).norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)))
    by_cases hi : i ∈ t <;> simp [hi, hP, hR]
  have hQ : 0 < Q.radius := by
    refine lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (inv_pos.2 (mul_pos two_pos hb))))
      (Q.le_radius_of_bound C fun n => ?_)
    have h : ‖Q n‖ ≤ 2 ^ n * ‖p n‖ := by
      simpa using norm_sum_le_of_le (f := A n) Finset.univ fun t _ => hA n t
    rw [Real.coe_toNNReal _ (by positivity), inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      mul_pow, mul_left_comm]
    exact h.trans (by gcongr; exact hC n)
  have hsmall : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ((0 : E), ρ) ∈ Metric.eball 0 Q.radius :=
    nhdsWithin_le_nhds
      ((continuous_const.prodMk continuous_id).tendsto' 0 0 rfl (Metric.eball_mem_nhds _ hQ))
  obtain ⟨ρ, hρ, hρ0 : ρ ≠ 0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ0, fun z => Q.sum (z, ρ), ((Q.hasFPowerSeriesOnBall hQ).analyticAt_of_mem
    hρ).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : E × ℂ) hp.r_pos,
    ((continuous_fst.prodMk continuous_const).tendsto' 0 (0, ρ) rfl).eventually
      (Metric.isOpen_eball.mem_nhds hρ)] with y hy hyρ φ hφ
  ext v
  have hφS : φ ∘L S = (ρ⁻¹ * y.2) • φ := by
    rw [mul_smul, ← hφ]
    ext u
    simp [hρ0]
  have hpn (n : ℕ) : p n (fun _ => y) = ∑ t : Finset (Fin n), (ρ⁻¹ * y.2) ^ t.card *
      p n fun i => t.piecewise (fun _ => R) (fun _ => P) i (y.1, ρ) := by
    have hy' : (fun _ : Fin n => y) =
        (fun _ => (ρ⁻¹ * y.2) • R (y.1, ρ)) + fun _ => P (y.1, ρ) := by
      funext i
      ext <;> simp [R, P, mul_right_comm, hρ0]
    rw [hy', ContinuousMultilinearMap.map_add_univ]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.prod_const]
    refine (congrArg (p n) (funext fun i => ?_)).trans ((p n).map_piecewise_smul _ _ t)
    by_cases hi : i ∈ t <;> simp [hi]
  have h1 := (φ ∘L ContinuousLinearMap.apply ℂ V v).hasSum (Q.hasSum hyρ)
  have h2 := (hp.hasSum hy).mul_right (φ v)
  rw [zero_add] at h2
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [hpn, Finset.sum_mul]
  simp [Q, A, wprep_eigen_pow hφS, mul_left_comm, mul_assoc]

/-- There are a complex Banach space `V`, continuous linear operators `S` and `B` on `V`, a
continuous linear functional `e` on `V` and a vector `v` such that `‖S‖ ≤ 1`, `B (S u) = u` and
`e (S u) = 0` for all `u`, `B v = 0` and `e v = 1`. The proof takes the bounded sequences, their
right and left shifts, the term of index `0` and the sequence `1, 0, 0, …`. -/
private theorem wprep_exists_shift :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : CompleteSpace V)
      (S B : V →L[ℂ] V) (e : V →L[ℂ] ℂ) (v : V),
      ‖S‖ ≤ 1 ∧ (∀ u, B (S u) = u) ∧ (∀ u, e (S u) = 0) ∧ B v = 0 ∧ e v = 1 := by
  have hx (x : ℕ →ᵇ ℂ) (n : ℕ) : ‖(n.casesOn 0 x : ℂ)‖ ≤ ‖x‖ := by
    rcases n with _ | n
    · simp
    · exact x.norm_coe_le_norm n
  let S : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) := LinearMap.mkContinuous
    { toFun := fun x => .ofNormedAddCommGroupDiscrete (fun n => n.casesOn 0 x) ‖x‖ (hx x)
      map_add' := fun x y => by ext (_ | n) <;> simp
      map_smul' := fun c x => by ext (_ | n) <;> simp } 1 fun x => by
        rw [one_mul]
        exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (hx x)
  let B : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
    BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.succ, continuous_of_discreteTopology⟩
  exact ⟨ℕ →ᵇ ℂ, inferInstance, inferInstance, inferInstance, S, B,
    BoundedContinuousFunction.evalCLM ℂ 0, 1 - S 1, LinearMap.mkContinuous_norm_le _ zero_le_one _,
    fun _ => rfl, fun _ => rfl, by ext n; simp [B, S], by simp [S]⟩

/-- Let `F` be a complex normed space, `V` a complex Banach space, and `U : F → V →L[ℂ] V` analytic
at `0` with `U 0 = 1`. Then `U y` is invertible for all `y` near `0`, and `y ↦ (U y)⁻¹ (x y)` is
analytic at `0` for every `x : F → V` that is analytic at `0`. -/
private theorem wprep_inverse {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {U : F → V →L[ℂ] V}
    (hU : AnalyticAt ℂ U 0) (h0 : U 0 = 1) :
    (∀ᶠ y in 𝓝 0, IsUnit (U y)) ∧ ∀ x : F → V, AnalyticAt ℂ x 0 →
      AnalyticAt ℂ (fun y => Ring.inverse (U y) (x y)) 0 :=
  ⟨hU.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (h0 ▸ isUnit_one)), fun _ hx =>
    ((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear _).comp₂
      ((analyticAt_inverse (𝕜 := ℂ) (1 : (V →L[ℂ] V)ˣ)).comp_of_eq hU h0) hx⟩

/-- Let `E` be a complex normed space and let `f : E × ℂ → ℂ` be analytic at `0`, with
`f (0, w) = w ^ d` for all `w` near `0`. Then there are functions `a j` on `E`, for `j < d`, that
are analytic at `0` and vanish there, and a function `q` on `E × ℂ`, analytic at `0` with `q 0 = 1`,
such that `f (z, w) * q (z, w) = w ^ d + ∑_{j < d} a j z * w ^ j` for all `(z, w)` near `0`. -/
private theorem wprep_of_slice_eq_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {d : ℕ}
    (hd : ∀ᶠ w in 𝓝 (0 : ℂ), f (0, w) = w ^ d) :
    ∃ (a : Fin d → E → ℂ) (q : E × ℂ → ℂ), (∀ j, AnalyticAt ℂ (a j) 0) ∧ (∀ j, a j 0 = 0) ∧
      AnalyticAt ℂ q 0 ∧ q 0 = 1 ∧ ∀ᶠ y in 𝓝 (0 : E × ℂ),
        f y * q y = y.2 ^ d + ∑ j : Fin d, a j y.1 * y.2 ^ (j : ℕ) := by
  obtain ⟨V, _, _, _, S₀, B₀, e, v, hS₀, hBS₀, heS₀, hBv₀, hev⟩ := wprep_exists_shift
  obtain ⟨ρ, hρ, M, hM, hMφ⟩ := wprep_exists_operator hf hS₀
  -- The scaled shifts `S`, `B`, the operator `T z` to invert, and the solution `x z`.
  let S := ρ • S₀
  let B := ρ⁻¹ • B₀
  have hBS : B * S = 1 := by
    ext u
    simp [B, S, hBS₀, hρ]
  have heS (u : V) : e (S u) = 0 := by simp [S, heS₀]
  have hBv : B v = 0 := by simp [B, hBv₀]
  let T : E → V →L[ℂ] V := fun z => 1 + (M z - M 0) * B ^ d
  let x : E → V := fun z => Ring.inverse (T z) ((S ^ d) v)
  let q : E × ℂ → ℂ := fun y => e (Ring.inverse (1 - y.2 • B) ((B ^ d) (x y.1)))
  have hT0 : T 0 = 1 := by simp [T]
  obtain ⟨hTu, hTi⟩ := wprep_inverse (U := T) (by fun_prop) hT0
  obtain ⟨hBu, hBi⟩ := wprep_inverse (U := fun y : E × ℂ => 1 - y.2 • B)
    (analyticAt_const.sub (analyticAt_snd.smul analyticAt_const)) (by simp)
  have hx : AnalyticAt ℂ x 0 := hTi _ analyticAt_const
  have hx0 : x 0 = (S ^ d) v := by simp [x, hT0]
  have hq : AnalyticAt ℂ q 0 := (e.analyticAt _).comp
    (hBi _ (((B ^ d).analyticAt _).comp (hx.comp_of_eq analyticAt_fst rfl)))
  refine ⟨fun j z => -e ((B ^ (j : ℕ)) (x z)), q, fun j =>
    ((e.analyticAt _).comp (((B ^ (j : ℕ)).analyticAt _).comp hx)).neg, fun j => ?_, hq, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.isLt
    have hSd : S ^ d = S ^ (j : ℕ) * (S * S ^ k) := by
      rw [← pow_succ', ← pow_add, ← add_assoc, ← hk]
    have h := congr(e ($(pow_mul_pow_eq_one (j : ℕ) hBS) (S ((S ^ k) v))))
    simpa [hx0, hSd, heS] using h
  · simpa [q, hx0, hev] using congr(e ($(pow_mul_pow_eq_one d hBS) v))
  have h0 : Filter.Tendsto (fun y : E × ℂ => ((0 : E), y.2)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
  filter_upwards [(continuous_fst.tendsto' _ _ rfl).eventually hTu, hBu, hMφ, h0.eventually hMφ,
    (continuous_snd.tendsto' _ _ rfl).eventually hd] with y hTy hBy hy hy0 hyd
  -- `φ` evaluates at `y.2` the power series that a sequence stands for.
  let φ : V →L[ℂ] ℂ := e ∘L Ring.inverse (1 - y.2 • B)
  have hφ (u : V) : φ ((1 - y.2 • B) u) = e u := congr(e ($(Ring.inverse_mul_cancel _ hBy) u))
  have hφS : φ ∘L S = y.2 • φ := by
    ext u
    have h := hφ (S u)
    simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul, heS,
      show B (S u) = u from congr($hBS u)] at h
    exact sub_eq_zero.1 h
  have hφv : φ v = 1 := by simpa [hBv, hev] using hφ v
  have hφB (u : V) : φ u - y.2 ^ d * φ ((B ^ d) u) =
      ∑ j : Fin d, e ((B ^ (j : ℕ)) u) * y.2 ^ (j : ℕ) := by
    have h := hφ ((∑ j ∈ Finset.range d, (y.2 • B) ^ j) u)
    rw [← mul_apply_eq_comp, mul_neg_geom_sum] at h
    simpa [smul_pow, Finset.sum_range, mul_comm] using h
  have hφT : φ (x y.1) + (φ (M y.1 ((B ^ d) (x y.1))) - φ (M 0 ((B ^ d) (x y.1)))) = y.2 ^ d := by
    have h := congr(φ ($(Ring.mul_inverse_cancel _ hTy) ((S ^ d) v)))
    rw [one_apply_eq_self, wprep_eigen_pow hφS, hφv, mul_one, mul_apply_eq_comp] at h
    rw [← h]
    simp [T, x]
  rw [show φ (M y.1 _) = f y * φ _ from congr($(hy φ hφS) _),
    show φ (M 0 _) = f (0, y.2) * φ _ from congr($(hy0 φ hφS) _), hyd] at hφT
  simp only [neg_mul, Finset.sum_neg_distrib, ← hφB]
  change f y * φ ((B ^ d) (x y.1)) = _
  linear_combination hφT

/--
**Weierstrass preparation theorem.** Let $E$ be a finite-dimensional normed vector space over
$\mathbb{C}$ and let $f : E \times \mathbb{C} \to \mathbb{C}$ be analytic at $0$. Suppose that for
some $d \in \mathbb{N}$ and some $g : \mathbb{C} \to \mathbb{C}$ analytic at $0$ with $g(0) \ne 0$,
$f(0, w) = w^d g(w)$ for all $w$ in a neighbourhood of $0$. Then there are functions
$a_0, \dots, a_{d-1} : E \to \mathbb{C}$, each analytic at $0$ with $a_j(0) = 0$, a function
$u : E \times \mathbb{C} \to \mathbb{C}$ analytic at $0$ with $u(0) \ne 0$, and an open set
$U \subseteq E \times \mathbb{C}$ containing $0$ such that
$f(z, w) = u(z, w) \bigl(w^d + \sum_{j=0}^{d-1} a_j(z) w^j\bigr)$ for all $(z, w) \in U$.
The finite-dimensionality assumption is the source's; the proof does not need it.

Source: Weierstrass
preparation theorem in several complex variables; see Hörmander; Lean is finite-dimensional E × ℂ
product form, order d slice factorization w^d g w, Weierstrass polynomial with vanishing
coefficients and unit u, local open U, fixed field ℂ specialization.

Proves `Wanted` entry `weierstrass_preparation`.
-/
public theorem weierstrass_preparation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [_hE : FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0 : E × ℂ))
    {d : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (0 : ℂ)) (hg0 : g (0 : ℂ) ≠ 0)
    (h_order : ∀ᶠ w in 𝓝 (0 : ℂ), f ((0 : E), w) = w ^ d * g w) :
    ∃ (a : Fin d → E → ℂ) (u : E × ℂ → ℂ),
      (∀ j, AnalyticAt ℂ (a j) (0 : E)) ∧
      (∀ j, a j (0 : E) = 0) ∧
      AnalyticAt ℂ u (0 : E × ℂ) ∧ u (0 : E × ℂ) ≠ 0 ∧
      ∃ U : Set (E × ℂ), IsOpen U ∧ (0 : E × ℂ) ∈ U ∧
        ∀ p ∈ U, f p = u p * (p.2 ^ d + ∑ j : Fin d, a j p.1 * p.2 ^ (j : ℕ)) := by
  have hgy : AnalyticAt ℂ (fun y : E × ℂ => g y.2) 0 := hg.comp_of_eq analyticAt_snd rfl
  obtain ⟨a, q, ha, ha0, hq, hq0, h⟩ := wprep_of_slice_eq_pow (hf.mul (hgy.inv hg0)) (d := d) (by
    filter_upwards [h_order, hg.continuousAt.eventually_ne hg0] with w hw hgw
    simp [hw, hgw])
  have hq0' : q 0 ≠ 0 := hq0 ▸ one_ne_zero
  obtain ⟨U, hU, hUo, h0⟩ := eventually_nhds_iff.1 (h.and
    ((hgy.continuousAt.eventually_ne hg0).and (hq.continuousAt.eventually_ne hq0')))
  refine ⟨a, fun y => g y.2 * (q y)⁻¹, ha, ha0, hgy.mul (hq.inv hq0'),
    mul_ne_zero hg0 (inv_ne_zero hq0'), U, hUo, h0, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hU y hy
  rw [← h1]
  simp only [Pi.mul_apply, Pi.inv_apply]
  field_simp

end MathlibExt.Analysis.Complex.WeierstrassPreparationWanted
