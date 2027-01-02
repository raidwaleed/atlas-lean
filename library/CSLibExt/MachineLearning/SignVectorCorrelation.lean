/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import MathlibExt.Probability.HoeffdingBounded
import Mathlib.Tactic

/-!
# Correlation tail for independent sign vectors

Draw two sign vectors $\varepsilon, \delta \in \{-1, 1\}^n$ independently and uniformly, and
normalize them to the unit vectors $u = \varepsilon / \sqrt n$ and $v = \delta / \sqrt n$. How large
is their inner product? It is the average of the products $Z_i = \varepsilon_i \delta_i$, which are
independent uniform signs, so it exceeds $\gamma$ in absolute value with probability at most
$2 e^{-n \gamma^2 / 2}$.

* `normalizedSignVector`, `inner_normalizedSignVector`: the vector $x / \sqrt n$ of a sign vector
  $x$, and the inner product of two of them, the average of the products of their signs.
* `iIndepFun_signProduct`: the products $Z_i$ are independent, and each is $1$ or $-1$ with
  probability $1/2$.
* `measureReal_le_abs_inner_le`: for $\gamma > 0$, the probability that
  $|\langle u, v \rangle| \ge \gamma$ is that of $|\frac1n \sum_i Z_i| \ge \gamma$, and it is at
  most $2 e^{-n \gamma^2 / 2}$.
* `one_le_abs_inner_normalizedSignVector_iff`, `abs_inner_normalizedSignVector_le_one`: for all
  sign vectors and $n \ge 1$, $|\langle u, v \rangle| \ge 1$ holds if and only if $v = u$ or
  $v = -u$; and $|\langle u, v \rangle| \le 1$ for every $n$.

**Reading.** For $n = 200$ and $\gamma = 1/2$, the probability that the inner product of two random
normalized sign vectors is at least $1/2$ in absolute value is at most $2 e^{-25}$. The bound is
Hoeffding's inequality for the average of the $n$ signs $Z_i$, each in $[-1, 1]$ with mean $0$.

Signs are written as Booleans: the coordinate $i$ of a sign vector $x$ is $1$ if $x_i$ is true and
$-1$ otherwise. The uniform law on the sign vectors is the uniform law on the finite set of all of
them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace

namespace Cslib.MachineLearning.Rademacher

open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype (rademacherSign)
open MathlibExt.Probability.Combinatorics.RandomSubset (fairLaw_eq_uniformOn iIndepFun_fairLaw
  fairLaw_real_eval_eq_true)

variable {n : ℕ}

/-- **The normalized sign vector: for $n \in \mathbb{N}$ and a sign vector $x$, given as $n$
Booleans, the vector of $\mathbb{R}^n$ whose coordinate $i$ is $1 / \sqrt n$ if $x_i$ is true and
$-1 / \sqrt n$ otherwise.** For $n \ge 1$ it is a unit vector.

Source: introduced here as notation. -/
noncomputable def normalizedSignVector (x : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => rademacherSign ℝ x i / √n

/-- **For $n \in \mathbb{N}$ and two sign vectors $x, y \in \{-1, 1\}^n$, the inner product of
$x / \sqrt n$ and $y / \sqrt n$ is $\frac1n \sum_i x_i y_i$.**

Source: derived here. -/
theorem inner_normalizedSignVector (x y : Fin n → Bool) :
    ⟪normalizedSignVector x, normalizedSignVector y⟫_ℝ =
      (1 / n : ℝ) * ∑ i, rademacherSign ℝ x i * rademacherSign ℝ y i := by
  simp only [normalizedSignVector, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact i.elim0
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_mul_div_comm, Real.mul_self_sqrt hn'.le]
    field_simp

-- A sign is `1` or `-1`.
private theorem rademacherSign_eq_or (x : Fin n → Bool) (i : Fin n) :
    rademacherSign ℝ x i = 1 ∨ rademacherSign ℝ x i = -1 := by
  unfold rademacherSign
  split_ifs
  · left; rfl
  · right; rfl

-- The product of two signs is the sign of their agreement.
private theorem rademacherSign_mul (x y : Fin n → Bool) (i : Fin n) :
    rademacherSign ℝ x i * rademacherSign ℝ y i =
      rademacherSign ℝ (fun j => x j == y j) i := by
  unfold rademacherSign
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

-- Comparing with a fixed sign vector is a bijection of the sign vectors, its own inverse.
private def agreeEquiv (x : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun y j := x j == y j
  invFun y j := x j == y j
  left_inv y := funext fun j => by
    change (x j == (x j == y j)) = y j
    cases x j <;> cases y j <;> rfl
  right_inv y := funext fun j => by
    change (x j == (x j == y j)) = y j
    cases x j <;> cases y j <;> rfl

-- The uniform law on the sign vectors is invariant under every bijection.
private theorem uniformOn_preimage_equiv (e : (Fin n → Bool) ≃ (Fin n → Bool))
    (s : Set (Fin n → Bool)) :
    uniformOn (Set.univ : Set (Fin n → Bool)) (e ⁻¹' s) = uniformOn Set.univ s := by
  rw [uniformOn_univ, uniformOn_univ, ← e.image_symm_eq_preimage,
    Measure.count_injective_image e.symm.injective]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε δ : Ω → Fin n → Bool}

-- For independent uniform sign vectors `ε` and `δ`, the vector of agreements
-- `(ε_i = δ_i)_i` is uniform.
private theorem hasLaw_agree (hε : HasLaw ε (uniformOn Set.univ) μ)
    (hδ : HasLaw δ (uniformOn Set.univ) μ) (hεδ : IndepFun ε δ μ) :
    HasLaw (fun ω j => ε ω j == δ ω j) (uniformOn Set.univ) μ := by
  have hmeas : AEMeasurable (fun ω => (ε ω, δ ω)) μ := hε.aemeasurable.prodMk hδ.aemeasurable
  have hpair : μ.map (fun ω => (ε ω, δ ω)) =
      (uniformOn (Set.univ : Set (Fin n → Bool))).prod (uniformOn Set.univ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hε.aemeasurable hδ.aemeasurable).1 hεδ,
      hε.map_eq, hδ.map_eq]
  have hG : Measurable fun p : (Fin n → Bool) × (Fin n → Bool) => fun j => p.1 j == p.2 j :=
    measurable_of_countable _
  refine ⟨hG.comp_aemeasurable hmeas, ?_⟩
  change μ.map ((fun p : (Fin n → Bool) × (Fin n → Bool) => fun j => p.1 j == p.2 j) ∘
    fun ω => (ε ω, δ ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hmeas, hpair]
  ext s hs
  rw [Measure.map_apply hG hs, Measure.prod_apply (hG hs)]
  have hsec : ∀ x : Fin n → Bool,
      uniformOn Set.univ (Prod.mk x ⁻¹'
        ((fun p : (Fin n → Bool) × (Fin n → Bool) => fun j => p.1 j == p.2 j) ⁻¹' s)) =
        uniformOn (Set.univ : Set (Fin n → Bool)) s := fun x =>
    uniformOn_preimage_equiv (agreeEquiv x) s
  simp only [hsec, lintegral_const, measure_univ, mul_one]

/-- **Products of independent uniform signs: for $n \in \mathbb{N}$ and random sign vectors
$\varepsilon, \delta \in \{-1, 1\}^n$ on a probability space, independent and each with the
uniform law on $\{-1, 1\}^n$, the products $Z_i = \varepsilon_i \delta_i$, $i = 1, \dots, n$, are
independent, and each of them is $1$ with probability $1/2$ and $-1$ with probability $1/2$.**

Source: derived here. -/
theorem iIndepFun_signProduct (hε : HasLaw ε (uniformOn Set.univ) μ)
    (hδ : HasLaw δ (uniformOn Set.univ) μ) (hεδ : IndepFun ε δ μ) :
    iIndepFun (fun i ω => rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i) μ ∧
      ∀ i, μ.real {ω | rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i = 1} = 1 / 2 ∧
        μ.real {ω | rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i = -1} = 1 / 2 := by
  have hW := hasLaw_agree hε hδ hεδ
  set W : Ω → Fin n → Bool := fun ω j => ε ω j == δ ω j with hWdef
  have hZ : ∀ i ω, rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i =
      rademacherSign ℝ (W ω) i := fun i ω => rademacherSign_mul _ _ i
  simp only [hZ]
  have hf : ∀ i, Measurable fun x : Fin n → Bool => rademacherSign ℝ x i :=
    fun _ => measurable_of_countable _
  refine ⟨?_, fun i => ?_⟩
  · -- transfer the independence of the coordinates through the law of `W`
    have hcoord : iIndepFun (fun (i : Fin n) (x : Fin n → Bool) => rademacherSign ℝ x i)
        (uniformOn (Set.univ : Set (Fin n → Bool))) := by
      rw [← fairLaw_eq_uniformOn]
      exact iIndepFun_fairLaw.comp (fun _ b => if b then (1 : ℝ) else -1)
        fun _ => measurable_of_countable _
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).1 hcoord
    refine (iIndepFun_iff_map_fun_eq_pi_map
      fun i => (hf i).comp_aemeasurable hW.aemeasurable).2 ?_
    have hF : Measurable fun (x : Fin n → Bool) (i : Fin n) => rademacherSign ℝ x i :=
      measurable_of_countable _
    have e1 : μ.map (fun ω i => rademacherSign ℝ (W ω) i) =
        (μ.map W).map fun x i => rademacherSign ℝ x i := by
      rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hW.aemeasurable]
      rfl
    have e2 : ∀ i, μ.map (fun ω => rademacherSign ℝ (W ω) i) =
        (μ.map W).map fun x => rademacherSign ℝ x i := fun i => by
      rw [AEMeasurable.map_map_of_aemeasurable (hf i).aemeasurable hW.aemeasurable]
      rfl
    change μ.map (fun ω i => rademacherSign ℝ (W ω) i) =
      Measure.pi fun i => μ.map fun ω => rademacherSign ℝ (W ω) i
    rw [e1, hW.map_eq, h1]
    simp only [e2, hW.map_eq]
  · have htrue : {ω | rademacherSign ℝ (W ω) i = 1} = W ⁻¹' {x | x i = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, rademacherSign]
      cases W ω i <;> norm_num
    have hfalse : {ω | rademacherSign ℝ (W ω) i = -1} = W ⁻¹' {x | x i = true}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, rademacherSign]
      cases W ω i <;> norm_num
    have hmeas : MeasurableSet {x : Fin n → Bool | x i = true} := (Set.to_countable _).measurableSet
    have hS : uniformOn (Set.univ : Set (Fin n → Bool)) {x | x i = true} = 1 / 2 := by
      have h := fairLaw_real_eval_eq_true (α := Fin n) i
      rw [fairLaw_eq_uniformOn, measureReal_def] at h
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h, one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, one_div]
    have hp : μ (W ⁻¹' {x | x i = true}) = 1 / 2 := by
      rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable hmeas, hW.map_eq, hS]
    have hq : μ (W ⁻¹' {x | x i = true}ᶜ) = 1 / 2 := by
      rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable hmeas.compl, hW.map_eq,
        measure_compl hmeas (measure_ne_top _ _), measure_univ, hS]
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← ENNReal.add_halves 1]
      simp
    refine ⟨?_, ?_⟩
    · rw [htrue, measureReal_def, hp]
      norm_num
    · rw [hfalse, measureReal_def, hq]
      norm_num

/-- **Correlation tail for independent sign vectors: for $n \in \mathbb{N}$, random sign vectors
$\varepsilon, \delta \in \{-1, 1\}^n$ on a probability space, independent and each with the
uniform law on $\{-1, 1\}^n$, $u = \varepsilon / \sqrt n$, $v = \delta / \sqrt n$,
$Z_i = \varepsilon_i \delta_i$ and every real $\gamma > 0$: the probability that
$|\langle u, v \rangle| \ge \gamma$ equals the probability that
$|\frac1n \sum_{i = 1}^n Z_i| \ge \gamma$, and it is at most $2 e^{-n \gamma^2 / 2}$.**

Source: derived here, from Hoeffding's inequality for averages of independent bounded
variables. -/
theorem measureReal_le_abs_inner_le (hε : HasLaw ε (uniformOn Set.univ) μ)
    (hδ : HasLaw δ (uniformOn Set.univ) μ) (hεδ : IndepFun ε δ μ) {γ : ℝ} (hγ : 0 < γ) :
    μ.real {ω | γ ≤ |⟪normalizedSignVector (ε ω), normalizedSignVector (δ ω)⟫_ℝ|} =
        μ.real {ω | γ ≤
          |(1 / n : ℝ) * ∑ i, rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i|} ∧
      μ.real {ω | γ ≤ |⟪normalizedSignVector (ε ω), normalizedSignVector (δ ω)⟫_ℝ|} ≤
        2 * exp (-(n * γ ^ 2 / 2)) := by
  have heq : {ω | γ ≤ |⟪normalizedSignVector (ε ω), normalizedSignVector (δ ω)⟫_ℝ|} =
      {ω | γ ≤ |(1 / n : ℝ) * ∑ i, rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, inner_normalizedSignVector]
  refine ⟨by rw [heq], ?_⟩
  rw [heq]
  obtain ⟨hind, -⟩ := iIndepFun_signProduct hε hδ hεδ
  set Z : Fin n → Ω → ℝ := fun i ω => rademacherSign ℝ (ε ω) i * rademacherSign ℝ (δ ω) i
    with hZdef
  have hZm : ∀ i, AEMeasurable (Z i) μ := fun i =>
    ((measurable_of_countable fun x : (Fin n → Bool) × (Fin n → Bool) =>
      rademacherSign ℝ x.1 i * rademacherSign ℝ x.2 i).comp_aemeasurable
        (hε.aemeasurable.prodMk hδ.aemeasurable))
  have hZb : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by
      rcases rademacherSign_eq_or (ε ω) i with h1 | h1 <;>
        rcases rademacherSign_eq_or (δ ω) i with h2 | h2 <;>
          simp [hZdef, h1, h2]
  -- each product sign has mean `0`: the law of the agreements is uniform, and flipping one
  -- coordinate preserves it and changes the sign
  have hW := hasLaw_agree hε hδ hεδ
  have hmean : ∀ i, μ[Z i] = 0 := by
    intro i
    have hZW : Z i = fun ω => rademacherSign ℝ (fun j => ε ω j == δ ω j) i := by
      funext ω
      exact rademacherSign_mul _ _ i
    have hf : Measurable fun x : Fin n → Bool => rademacherSign ℝ x i := measurable_of_countable _
    rw [hZW, ← integral_map hW.aemeasurable hf.aestronglyMeasurable, hW.map_eq]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i (!(x i))
        invFun := fun x => Function.update x i (!(x i))
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    let em : (Fin n → Bool) ≃ᵐ (Fin n → Bool) :=
      { toEquiv := e
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    have hmp : MeasurePreserving em (uniformOn (Set.univ : Set (Fin n → Bool)))
        (uniformOn Set.univ) := by
      refine ⟨em.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply em.measurable hs]
      exact uniformOn_preimage_equiv e s
    have hflip : ∀ x, rademacherSign ℝ (em x) i = -rademacherSign ℝ x i := fun x => by
      change rademacherSign ℝ (Function.update x i (!(x i))) i = _
      unfold rademacherSign
      cases x i <;> simp
    have h := hmp.integral_comp em.measurableEmbedding fun x => rademacherSign ℝ x i
    simp only [hflip, integral_neg] at h
    linarith
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind hZm hZb
    hγ.le
  simp only [hmean, sum_const_zero, mul_zero, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  ring

-- The square of a sign is `1`.
private theorem rademacherSign_sq (x : Fin n → Bool) (i : Fin n) :
    rademacherSign ℝ x i ^ 2 = 1 := by
  rcases rademacherSign_eq_or x i with h | h <;> rw [h] <;> norm_num

-- For `n ≥ 1`, a normalized sign vector has norm `1`.
private theorem norm_normalizedSignVector_sq (hn : 1 ≤ n) (x : Fin n → Bool) :
    ‖normalizedSignVector x‖ ^ 2 = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [normalizedSignVector, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, div_pow,
    rademacherSign_sq]
  rw [Real.sq_sqrt hn'.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **For $n \ge 1$ and two sign vectors $x, y \in \{-1, 1\}^n$, with $u = x / \sqrt n$ and
$v = y / \sqrt n$: $|\langle u, v \rangle| \ge 1$ holds if and only if $v = u$ or $v = -u$.**

Source: derived here. -/
theorem one_le_abs_inner_normalizedSignVector_iff (hn : 1 ≤ n) (x y : Fin n → Bool) :
    1 ≤ |⟪normalizedSignVector x, normalizedSignVector y⟫_ℝ| ↔
      normalizedSignVector y = normalizedSignVector x ∨
        normalizedSignVector y = -normalizedSignVector x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm : ‖normalizedSignVector x‖ ^ 2 = 1 := norm_normalizedSignVector_sq hn x
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  constructor
  · intro h
    rw [inner_normalizedSignVector] at h
    set c : Fin n → ℝ := fun i => rademacherSign ℝ x i * rademacherSign ℝ y i with hc
    have hc1 : ∀ i, c i = 1 ∨ c i = -1 := fun i => by
      rcases rademacherSign_eq_or x i with h1 | h1 <;>
        rcases rademacherSign_eq_or y i with h2 | h2 <;> simp [hc, h1, h2]
    have hsum_le : ∀ i ∈ univ, 0 ≤ 1 - c i := fun i _ => by
      rcases hc1 i with h | h <;> rw [h] <;> norm_num
    have hsum_ge : ∀ i ∈ univ, 0 ≤ 1 + c i := fun i _ => by
      rcases hc1 i with h | h <;> rw [h] <;> norm_num
    have hn1 : ∑ _i : Fin n, (1 : ℝ) = n := by simp
    rcases le_abs'.1 h with hneg | hpos
    · -- every product is `-1`
      right
      have hS : ∑ i, c i ≤ -n := by
        rw [one_div, inv_mul_le_iff₀ hn'] at hneg
        linarith
      have h0 : ∑ i, (1 + c i) = 0 := by
        refine le_antisymm ?_ (sum_nonneg hsum_ge)
        rw [sum_add_distrib, hn1]
        linarith
      have hall := (sum_eq_zero_iff_of_nonneg hsum_ge).1 h0
      ext i
      have hci : c i = -1 := by linarith [hall i (mem_univ i)]
      have hy : rademacherSign ℝ y i = -rademacherSign ℝ x i := by
        have := rademacherSign_sq x i
        simp only [hc] at hci
        nlinarith [rademacherSign_sq y i]
      simp only [normalizedSignVector, PiLp.toLp_apply, PiLp.neg_apply, hy, neg_div]
    · -- every product is `1`
      left
      have hS : (n : ℝ) ≤ ∑ i, c i := by
        rw [one_div, le_inv_mul_iff₀ hn'] at hpos
        linarith
      have h0 : ∑ i, (1 - c i) = 0 := by
        refine le_antisymm ?_ (sum_nonneg hsum_le)
        rw [sum_sub_distrib, hn1]
        linarith
      have hall := (sum_eq_zero_iff_of_nonneg hsum_le).1 h0
      ext i
      have hci : c i = 1 := by linarith [hall i (mem_univ i)]
      have hy : rademacherSign ℝ y i = rademacherSign ℝ x i := by
        have := rademacherSign_sq x i
        simp only [hc] at hci
        nlinarith [rademacherSign_sq y i]
      simp only [normalizedSignVector, PiLp.toLp_apply, hy]
  · rintro (h | h)
    · rw [h, real_inner_self_eq_norm_sq, hnorm, abs_one]
    · rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hnorm, abs_neg, abs_one]

/-- **For $n \in \mathbb{N}$ and two sign vectors $x, y \in \{-1, 1\}^n$, with $u = x / \sqrt n$
and $v = y / \sqrt n$: $|\langle u, v \rangle| \le 1$.**

Source: derived here. -/
theorem abs_inner_normalizedSignVector_le_one (x y : Fin n → Bool) :
    |⟪normalizedSignVector x, normalizedSignVector y⟫_ℝ| ≤ 1 := by
  rw [inner_normalizedSignVector, abs_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have habs : |∑ i, rademacherSign ℝ x i * rademacherSign ℝ y i| ≤ n := by
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      have h1 : ∀ i, |rademacherSign ℝ x i * rademacherSign ℝ y i| = 1 := fun i => by
        rcases rademacherSign_eq_or x i with h1 | h1 <;>
          rcases rademacherSign_eq_or y i with h2 | h2 <;> simp [h1, h2]
      simp [h1]
    rw [abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hn', mul_one]
    exact habs

end Cslib.MachineLearning.Rademacher
