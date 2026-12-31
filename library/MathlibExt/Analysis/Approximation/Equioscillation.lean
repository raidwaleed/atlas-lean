/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial
import MathlibExt.Analysis.Normed.Module.BestApproximation

/-!
# Chebyshev equioscillation theorem and de la Vallée Poussin's theorem

Let `f` be a real-valued function on an interval `[a, b]` and let `p` be a real
polynomial of degree at most `n`. If the error `f - p` equioscillates at `n + 2`
points of `[a, b]`: the error satisfies `|f y - p.eval y| ≤ E` throughout
`[a, b]`, and there are `x₀ < x₁ < ⋯ < xₙ₊₁` in `[a, b]` and a sign
`σ = ±1` with `f (xᵢ) - p (xᵢ) = σ * (-1) ^ i * E` for all `i`, then `p` is the
*unique* best uniform approximation to `f` among polynomials of degree at most
`n` on `[a, b]`: no such polynomial has uniform error `< E` on `[a, b]`, and any
whose error is `≤ E` at the `n + 2` points `xᵢ` is `p` itself (in particular any with
uniform error `≤ E`).

More generally, de la Vallée Poussin's theorem says that if instead the error
`f - p` merely alternates with a one-sided lower bound `η` at `n + 2` points,
`η ≤ σ * (-1) ^ i * (f (xᵢ) - p (xᵢ))` for a weight `σ` with `|σ| ≤ 1`, then every
polynomial of degree at most `n` has uniform error at least `η` on `[a, b]`. The
classical statement, with a sign `σ = ±1`, is the special case.

Both theorems follow from one alternation lemma: a nonzero polynomial of degree
at most `n` cannot have its values at `n + 2` strictly increasing points
alternate in sign in the sense `(-1) ^ i * r (xᵢ) ≤ 0` for all `i`. The lemma is
proved by induction on `n`, factoring `r` at `x₀`, at `x₁`, or at a root in
`(x₀, x₁)` supplied by the intermediate value theorem, and applying the induction
hypothesis to `-s` where `r = (X - c) * s`.

For continuous functions on a nondegenerate compact interval, a best approximation
exists. Unless the fit is exact, the residual must alternate at `n + 2` extreme points:
with fewer sign changes, a sign-matching polynomial gives a uniform improvement.
See L. N. Trefethen, *Approximation Theory and Approximation Practice*
(SIAM, 2013), Chapter 10 (Theorem 10.1), and R. A. DeVore and G. G. Lorentz,
*Constructive Approximation*, Chapter 3.
-/

@[expose] public section

namespace MathlibExt.Analysis.Approximation.Equioscillation

open Polynomial

/-- A polynomial `p` of degree at most `n` equioscillates against `f` on `[a, b]`
with amplitude `E` and sign `σ = ±1` at the `n + 2` points `x 0 < ⋯ < x (n+1)`,
if `f (x i) - p (x i) = σ * (-1) ^ i * E` for every `i ≤ n + 1`, and
`|f y - p.eval y| ≤ E` for every `y ∈ [a, b]`. -/
def Equioscillates (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (p : ℝ[X]) (E σ : ℝ) (x : ℕ → ℝ) :
    Prop :=
  (σ = 1 ∨ σ = -1) ∧
  p.natDegree ≤ n ∧
  StrictMonoOn x (Set.Icc 0 (n + 1)) ∧
  (∀ i ∈ Set.Icc 0 (n + 1), x i ∈ Set.Icc a b) ∧
  (∀ i ∈ Set.Icc 0 (n + 1), f (x i) - p.eval (x i) = σ * (-1 : ℝ) ^ i * E) ∧
  (∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ E)

/-- **Alternation lemma.** If the values of a real polynomial `r` of degree at
most `n` at `n + 2` strictly increasing points alternate in sign, in the sense
that `(-1) ^ i * r (x i) ≤ 0` for every `i`, then `r = 0`. -/
private theorem eq_zero_of_alternating_le (n : ℕ) (r : ℝ[X]) (hr : r.natDegree ≤ n) (x : ℕ → ℝ)
    (hx : StrictMonoOn x (Set.Icc 0 (n + 1)))
    (hsign : ∀ i ∈ Set.Icc 0 (n + 1), (-1 : ℝ) ^ i * r.eval (x i) ≤ 0) : r = 0 := by
  induction n generalizing r x with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hr)] at hsign ⊢
    have h0 : r.coeff 0 ≤ 0 := by simpa using hsign 0 (by simp)
    have h1 : 0 ≤ r.coeff 0 := by simpa using hsign 1 (by simp)
    rw [h0.antisymm h1, C_0]
  | succ n ih =>
    have hs0 : r.eval (x 0) ≤ 0 := by simpa using hsign 0 (by simp)
    have hs1 : 0 ≤ r.eval (x 1) := by simpa using hsign 1 (by simp)
    have h01 : x 0 < x 1 := hx (by simp) (by simp) one_pos
    -- `c` is `x 0`, `x 1`, or a root strictly between them
    obtain ⟨c, hc, hrc⟩ := intermediate_value_Icc h01.le r.continuous.continuousOn ⟨hs0, hs1⟩
    have hfac := mul_divByMonic_eq_iff_isRoot.2 hrc
    set s := r /ₘ (X - C c) with hs
    have hdeg : (-s).natDegree ≤ n := by
      rw [natDegree_neg, hs, natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]
      omega
    have hev (t : ℝ) : r.eval t = (t - c) * s.eval t := by simp [← hfac]
    -- the induction hypothesis at `x 0, x 2, …, x (n + 2)` if `c = x 1`, and at
    -- `x 1, x 2, …, x (n + 2)` otherwise
    have hs' := ih (-s) hdeg (fun k => x (if k = 0 ∧ c = x 1 then 0 else k + 1))
      (fun i hi j hj hij => hx ⟨Nat.zero_le _, by have := hi.2; split_ifs <;> omega⟩
        ⟨Nat.zero_le _, by have := hj.2; split_ifs <;> omega⟩ (by split_ifs <;> omega))
      fun i hi => by
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          rw [hev] at hs0
          simpa using nonneg_of_mul_nonpos_right hs0 (sub_neg.2 h01)
        · have hi' : i + 1 ∈ Set.Icc 0 (n + 1 + 1) := ⟨Nat.zero_le _, Nat.succ_le_succ hi.2⟩
          have hct : c < x (i + 1) := by
            rcases Nat.eq_zero_or_pos i with rfl | h0
            · exact hc.2.lt_of_ne fun h1 => h ⟨rfl, h1⟩
            · exact hc.2.trans_lt (hx (by simp) hi' (by omega))
          refine nonpos_of_mul_nonpos_right (a := x (i + 1) - c) ?_ (sub_pos.2 hct)
          have h2 := hsign (i + 1) hi'
          rw [hev, pow_succ] at h2
          rw [eval_neg]
          linarith
    rw [← hfac, neg_eq_zero.1 hs', mul_zero]

/-- The absolute value of `(-1) ^ i * σ * z` is `|z|` when `σ = ±1`. -/
private theorem abs_neg_one_pow_mul_sigma_mul (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (i : ℕ) (z : ℝ) : |(-1 : ℝ) ^ i * σ * z| = |z| := by
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases hσ with rfl | rfl <;> simp

/-- **Reduction to the alternation lemma.** Let `p` and `q` be real polynomials of degree
at most `n`, let `σ ≠ 0`, and let `x 0 < ⋯ < x (n + 1)` be strictly increasing.
If `(-1) ^ i * σ * (p (x i) - q (x i)) ≤ 0` for every `i ≤ n + 1`, then `q = p`. -/
private theorem eq_of_alternating_sign {p q : ℝ[X]} {n : ℕ} {σ : ℝ} {x : ℕ → ℝ}
    (hσ : σ ≠ 0) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hx : StrictMonoOn x (Set.Icc 0 (n + 1)))
    (hs : ∀ i ∈ Set.Icc 0 (n + 1), (-1 : ℝ) ^ i * σ * (p.eval (x i) - q.eval (x i)) ≤ 0) :
    q = p := by
  have hr0 := eq_zero_of_alternating_le n (C σ * (p - q)) ((natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le_of_le hp hq).trans (max_self n).le)) x hx fun i hi => by
      simpa only [eval_mul, eval_C, eval_sub, mul_assoc] using hs i hi
  exact (sub_eq_zero.1 ((mul_eq_zero.1 hr0).resolve_left (C_ne_zero.2 hσ))).symm

/-- If `p` equioscillates against `f` on `[a, b]` at the points `x 0 < ⋯ < x (n + 1)`, then
`p` is the unique polynomial of degree at most `n` whose error at those `n + 2` points is at
most `E`. The special case of uniform error at most `E` on `[a, b]` shows that `p` is the
unique best uniform approximation to `f` among polynomials of degree at most `n`. -/
theorem eq_of_equioscillates {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]} {E σ : ℝ}
    {x : ℕ → ℝ} (heq : Equioscillates f a b n p E σ x) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) (herr : ∀ i ∈ Set.Icc 0 (n + 1), |f (x i) - q.eval (x i)| ≤ E) :
    q = p := by
  obtain ⟨hσ, hp, hx, -, halt, _⟩ := heq
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine eq_of_alternating_sign hσ0 hp hq hx fun i hi => ?_
  have h1 := (le_abs_self _).trans
    ((abs_neg_one_pow_mul_sigma_mul σ hσ i (f (x i) - q.eval (x i))).trans_le (herr i hi))
  have h2 : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h3 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  linear_combination h1 - (-1 : ℝ) ^ i * σ * halt i hi - E * σ ^ 2 * h2 - E * h3

/-- If `p` equioscillates against `f`, then no polynomial of degree at most `n`
has uniform error strictly less than `E` on `[a, b]`: `p` is a best uniform
approximation. -/
theorem not_lt_of_equioscillates {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]} {E σ : ℝ}
    {x : ℕ → ℝ} (heq : Equioscillates f a b n p E σ x) {q : ℝ[X]}
    (hq : q.natDegree ≤ n) : ¬ ∀ y ∈ Set.Icc a b, |f y - q.eval y| < E := by
  intro herr
  have h0 : (0 : ℕ) ∈ Set.Icc 0 (n + 1) := ⟨le_rfl, Nat.zero_le _⟩
  have hqp := eq_of_equioscillates heq hq fun i hi => (herr (x i) (heq.2.2.2.1 i hi)).le
  have herr0 := herr (x 0) (heq.2.2.2.1 0 h0)
  rw [hqp, heq.2.2.2.2.1 0 h0] at herr0
  rcases heq.1 with rfl | rfl <;>
    simp only [pow_zero, mul_one, one_mul, neg_mul, abs_neg] at herr0 <;>
    exact (le_abs_self E).not_gt herr0

/-- **De la Vallée Poussin's theorem.** If the error `f - p` of a polynomial
`p` of degree at most `n` alternates with a one-sided lower bound `η` at
`n + 2` strictly increasing points of `[a, b]`,
`η ≤ σ * (-1) ^ i * (f (x i) - p (x i))` for a weight `σ` with `|σ| ≤ 1`, then every
polynomial of degree at most `n` has uniform error at least `η` on `[a, b]`. The classical
statement, with a sign `σ = 1` or `σ = -1`, is the special case. -/
theorem de_la_vallee_poussin {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]} {η σ : ℝ}
    {x : ℕ → ℝ} (hσ : |σ| ≤ 1) (hp : p.natDegree ≤ n)
    (hx : StrictMonoOn x (Set.Icc 0 (n + 1)))
    (hxI : ∀ i ∈ Set.Icc 0 (n + 1), x i ∈ Set.Icc a b)
    (halt : ∀ i ∈ Set.Icc 0 (n + 1), η ≤ σ * (-1 : ℝ) ^ i * (f (x i) - p.eval (x i)))
    {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ¬ ∀ y ∈ Set.Icc a b, |f y - q.eval y| < η := by
  intro herr
  have h0 : (0 : ℕ) ∈ Set.Icc 0 (n + 1) := ⟨le_rfl, Nat.zero_le _⟩
  have hshrink (i : ℕ) (z : ℝ) : (-1 : ℝ) ^ i * σ * z ≤ |z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simpa using ((abs_nonneg _).trans_lt (herr (x 0) (hxI 0 h0))).trans_le (halt 0 h0)
  have hqp := eq_of_alternating_sign hσ0 hp hq hx fun i hi => by
    linarith [halt i hi, (hshrink i _).trans_lt (herr (x i) (hxI i hi))]
  have herr0 := herr (x 0) (hxI 0 h0)
  rw [hqp] at herr0
  linarith [halt 0 h0, hshrink 0 (f (x 0) - p.eval (x 0))]

open MathlibExt.Analysis.Normed.Module.BestApproximation

/-- Existence of a best uniform approximant follows by restricting the finite-dimensional
space of polynomials of bounded degree to the compact interval. -/
private theorem exists_best_uniform {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    ∃ (p : ℝ[X]) (E : ℝ), p.natDegree ≤ n ∧ 0 ≤ E ∧
      (∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ E) ∧
      ∀ q : ℝ[X], q.natDegree ≤ n → ¬ ∀ y ∈ Set.Icc a b, |f y - q.eval y| < E := by
  let K := Set.Icc a b
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  have : Nonempty K := ⟨⟨a, Set.left_mem_Icc.2 hab⟩⟩
  let P := degreeLE ℝ (n : WithBot ℕ)
  have : FiniteDimensional ℝ P := by
    classical
    exact (Submodule.fg_iff_finiteDimensional P).1
      ⟨(Finset.range (n + 1)).image (fun i => (X : ℝ[X]) ^ i), degreeLE_eq_span_X_pow.symm⟩
  let L := (toContinuousMapOnAlgHom (R := ℝ) K).toLinearMap
  let F : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hmin⟩ :=
    exists_bestApproximation_of_finiteDimensional (F := P.map L) F
  refine ⟨p, ‖F - L p‖, natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hp), norm_nonneg _,
    fun y hy => (F - L p).norm_coe_le_norm ⟨y, hy⟩, fun q hq hbetter => ?_⟩
  exact (hmin (L q) ⟨q, mem_degreeLE.2 (natDegree_le_iff_degree_le.1 hq), rfl⟩).not_gt
    ((F - L q).norm_lt_iff_of_nonempty.2 fun y => hbetter y y.2)

/-- In the exact-fit case every point is extremal; take equally spaced points. -/
private theorem equioscillates_zero {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {p : ℝ[X]}
    (hab : a < b) (hp : p.natDegree ≤ n)
    (hfit : ∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ 0) :
    ∃ x : ℕ → ℝ, Equioscillates f a b n p 0 1 x := by
  have hd : 0 < (b - a) / (n + 1) := div_pos (sub_pos.2 hab) (by positivity)
  have hx : ∀ i ∈ Set.Icc 0 (n + 1), a + (i : ℝ) * ((b - a) / (n + 1)) ∈ Set.Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi.2
    have h := mul_le_mul_of_nonneg_right hi' hd.le
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)] at h
    constructor <;> linarith [mul_nonneg i.cast_nonneg hd.le]
  refine ⟨fun i => a + (i : ℝ) * ((b - a) / (n + 1)), Or.inl rfl, hp, fun i _ j _ hij =>
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hd) _, hx, fun i hi => ?_, hfit⟩
  simpa using abs_nonpos_iff.1 (hfit _ (hx i hi))

/-- A continuous perturbation that has the sign of the error at every extremum
strictly decreases the uniform error bound `E` when its positive coefficient is small enough.
If no point attains `E`, the condition is vacuous and the error already stays below `E`. -/
private theorem exists_step_of_extremal_sign {α : Type*} [TopologicalSpace α]
    [CompactSpace α] (e q : C(α, ℝ)) {E : ℝ}
    (he : ∀ x, |e x| ≤ E)
    (hsign : ∀ x, |e x| = E → 0 < e x * q x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |e x - δ * q x| < E := by
  -- By compactness it suffices to treat `(δ, y)` near each `(0, x)`: use continuity if `|e x| < E`,
  -- and `(e y - δ * q y) ^ 2 = e y ^ 2 - δ * (2 * (e y * q y) - δ * q y ^ 2)` if `|e x| = E`.
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ x ∈ Set.univ, 0 < δ → |e x - δ * q x| < E := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    rcases (he x).lt_or_eq with h | h
    · have hc : Continuous fun z : ℝ × α => |e z.2 - z.1 * q z.2| := by fun_prop
      exact (hc.continuousAt.eventually_lt_const (by simpa using h)).mono fun _ hz _ => hz
    · have hc : Continuous fun z : ℝ × α => 2 * (e z.2 * q z.2) - z.1 * q z.2 ^ 2 := by fun_prop
      refine (hc.continuousAt.eventually_const_lt (u := 0)
        (by simpa using hsign x h)).mono fun z hz hδ => ?_
      refine abs_lt_of_sq_lt_sq ?_ ((abs_nonneg _).trans (he x))
      nlinarith [mul_pos hδ hz, sq_le_sq' (abs_le.1 (he z.2)).1 (abs_le.1 (he z.2)).2]
  obtain ⟨δ, h0, hδ⟩ := hev.exists_gt
  exact ⟨δ, h0, fun x => hδ x trivial h0⟩

/-- An increasing chain in which even indices belong to `S` and odd indices to `T`.
The parameter is its last index, so a chain ending at `k` has `k + 1` points. -/
private def AlternatingChain (S T : Set ℝ) (k : ℕ) : Prop :=
  ∃ x : ℕ → ℝ, StrictMonoOn x (Set.Iic k) ∧
    (∀ i ≤ k, Even i → x i ∈ S) ∧ (∀ i ≤ k, ¬ Even i → x i ∈ T)

private theorem alternating_prepend {S T U V : Set ℝ} {k : ℕ} {a : ℝ}
    (ha : a ∈ S) (hU : U ⊆ T) (hV : V ⊆ S) (hgt : ∀ z ∈ U ∪ V, a < z)
    (hc : AlternatingChain U V k) : AlternatingChain S T (k + 1) := by
  obtain ⟨x, hx, he, ho⟩ := hc
  have hflip (i : ℕ) : Even (i + 1) ↔ ¬ Even i := Nat.even_add_one
  have hmem (i : ℕ) (hi : i ≤ k) : x i ∈ U ∪ V :=
    (em (Even i)).imp (he i hi) (ho i hi)
  refine ⟨fun i => Nat.casesOn i a x, ?_, ?_, ?_⟩
  · rintro (_ | i) hi (_ | j) hj hij
    · exact absurd hij (lt_irrefl _)
    · exact hgt _ (hmem j (Nat.le_of_succ_le_succ hj))
    · exact absurd hij (Nat.not_lt_zero _)
    · exact hx (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (Nat.lt_of_succ_lt_succ hij)
  · rintro (_ | i) hi h
    · exact ha
    · exact hV (ho i (Nat.le_of_succ_le_succ hi) ((hflip i).1 h))
  · rintro (_ | i) hi h
    · exact absurd Even.zero h
    · exact hU (he i (Nat.le_of_succ_le_succ hi) (not_not.1 fun hn => h ((hflip i).2 hn)))

/-- If the two colors do not alternate often enough, a low-degree polynomial strictly
separates them. Its initial sign is also valid everywhere to the left of their first point. -/
private theorem sign_polynomial_of_no_chain (n : ℕ) {S T : Set ℝ} {a : ℝ}
    (hS : IsClosed S) (hT : IsClosed T) (hD : Disjoint S T) (ha : a ∈ S)
    (haMin : IsLeast (S ∪ T) a) (hno : ¬ AlternatingChain S T (n + 1)) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ (∀ x ∈ S, 0 < q.eval x) ∧
      (∀ x ∈ T, q.eval x < 0) ∧ ∀ x ≤ a, 0 < q.eval x := by
  induction n generalizing S T a with
  | zero =>
    refine ⟨1, by simp, fun _ _ => by simp, fun b hb => (hno ?_).elim, fun _ _ => by simp⟩
    have hT' : IsLeast T (sInf T) := hT.isLeast_csInf ⟨b, hb⟩ ⟨a, fun x hx => haMin.2 (.inr hx)⟩
    have hab : a < sInf T := (haMin.2 (.inr hT'.1)).lt_of_ne fun h =>
      Set.disjoint_left.1 hD ha (h ▸ hT'.1)
    refine alternating_prepend ha subset_rfl (Set.empty_subset _) (k := 0)
      (fun x hx => hab.trans_le (hT'.2 (by simpa using hx)))
      ⟨fun _ => sInf T, fun i hi j hj hij => ?_, fun _ _ _ => hT'.1, fun i hi h => ?_⟩
    · exact absurd (hij.trans_le hj) i.not_lt_zero
    · exact absurd (Nat.le_zero.1 hi ▸ Even.zero) h
  | succ n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · exact ⟨1, by simp, fun _ _ => by simp, fun _ hx => hx.elim, fun _ _ => by simp⟩
    obtain ⟨b, hb⟩ : ∃ b, IsLeast T b :=
      ⟨_, hT.isLeast_csInf ht ⟨a, fun x hx => haMin.2 (.inr hx)⟩⟩
    have hab : a < b := (haMin.2 (.inr hb.1)).lt_of_ne fun h =>
      Set.disjoint_left.1 hD ha (h ▸ hb.1)
    -- a point `c` between the last point `r ≤ b` of `S` and `b`
    obtain ⟨r, hr⟩ : ∃ r, IsGreatest (S ∩ Set.Iic b) r :=
      ⟨_, (hS.inter isClosed_Iic).isGreatest_csSup ⟨a, ha, hab.le⟩ ⟨b, fun x hx => hx.2⟩⟩
    have hrb : r < b := hr.1.2.lt_of_ne fun h => Set.disjoint_left.1 hD hr.1.1 (h ▸ hb.1)
    obtain ⟨c, hrc, hcb⟩ := exists_between hrb
    have hV : ∀ x ∈ S ∩ Set.Ici c, b < x := fun x hx => lt_of_not_ge fun hxb =>
      (hx.2.trans (hr.2 ⟨hx.1, hxb⟩)).not_gt hrc
    obtain ⟨q, hq, hPos, hNeg, hLeft⟩ := ih hT (hS.inter isClosed_Ici)
      (hD.symm.mono_right Set.inter_subset_left) hb.1
      ⟨.inl hb.1, fun x hx => hx.elim (fun hx => hb.2 hx) fun hx => (hV x hx).le⟩
      fun h => hno (alternating_prepend ha subset_rfl Set.inter_subset_left
        (fun x hx => hx.elim (fun hx => hab.trans_le (hb.2 hx)) fun hx => hab.trans (hV x hx)) h)
    have hfactor : (C c - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    refine ⟨(C c - X) * q, natDegree_mul_le.trans (by omega), fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩ <;> simp only [eval_mul, eval_sub, eval_C, eval_X]
    · rcases lt_or_ge x c with hxc | hxc
      · exact mul_pos (sub_pos.2 hxc) (hLeft x (hxc.trans hcb).le)
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hcb.trans (hV x ⟨hx, hxc⟩))) (hNeg x ⟨hx, hxc⟩)
    · exact mul_neg_of_neg_of_pos (sub_neg.2 (hcb.trans_le (hb.2 hx))) (hPos x hx)
    · exact mul_pos (sub_pos.2 ((hx.trans (haMin.2 (.inl hr.1.1))).trans_lt hrc))
        (hLeft x (hx.trans hab.le))

private theorem compact_error_level {e : ℝ → ℝ} {a b : ℝ}
    (he : ContinuousOn e (Set.Icc a b)) (E : ℝ) :
    IsCompact {x | x ∈ Set.Icc a b ∧ e x = E} :=
  isCompact_Icc.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := E))) fun _ hx => hx.1

private theorem equioscillates_of_chain {f : ℝ → ℝ} {a b E σ : ℝ} {n : ℕ} {p : ℝ[X]}
    {S T : Set ℝ} (hp : p.natDegree ≤ n) (hσ : σ = 1 ∨ σ = -1)
    (hS : ∀ y ∈ S, y ∈ Set.Icc a b ∧ f y - p.eval y = σ * E)
    (hT : ∀ y ∈ T, y ∈ Set.Icc a b ∧ f y - p.eval y = -σ * E)
    (hbound : ∀ y ∈ Set.Icc a b, |f y - p.eval y| ≤ E)
    (hchain : AlternatingChain S T (n + 1)) :
    ∃ x : ℕ → ℝ, Equioscillates f a b n p E σ x := by
  obtain ⟨x, hx, he, ho⟩ := hchain
  refine ⟨x, hσ, hp, fun i hi j hj hij => hx hi.2 hj.2 hij, fun i hi => ?_, fun i hi => ?_,
    hbound⟩ <;> by_cases hv : Even i
  · exact (hS _ (he i hi.2 hv)).1
  · exact (hT _ (ho i hi.2 hv)).1
  · rw [hv.neg_one_pow, mul_one]
    exact (hS _ (he i hi.2 hv)).2
  · rw [(Nat.not_even_iff_odd.1 hv).neg_one_pow, mul_neg_one]
    exact (hT _ (ho i hi.2 hv)).2

end MathlibExt.Analysis.Approximation.Equioscillation

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

open Polynomial Equioscillation

/-- **Existence and equioscillation of the best approximation** (Chebyshev's alternation
theorem, necessity and existence). A continuous function on a nondegenerate compact interval
has an equioscillating approximation of degree at most `n`, with the maximum absolute error
attained at `n + 2` alternating points. By `not_lt_of_equioscillates` and `eq_of_equioscillates`,
this is the unique best approximation. See Trefethen, *Approximation Theory and Approximation
Practice*, Theorem 10.1. -/
theorem exists_equioscillates_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    ∃ (p : ℝ[X]) (E σ : ℝ) (x : ℕ → ℝ), Equioscillates f a b n p E σ x := by
  obtain ⟨p, E, hp, hE, hbound, hbest⟩ := exists_best_uniform hab.le hf n
  rcases hE.eq_or_lt with rfl | hEpos
  · obtain ⟨x, hx⟩ := equioscillates_zero hab hp hbound
    exact ⟨p, 0, 1, x, hx⟩
  let K := Set.Icc a b
  let e : ℝ → ℝ := fun x => f x - p.eval x
  have hcont : ContinuousOn e K := hf.sub p.continuous.continuousOn
  let S : Set ℝ := {x | x ∈ K ∧ e x = E}
  let T : Set ℝ := {x | x ∈ K ∧ e x = -E}
  have hS : IsCompact S := compact_error_level hcont E
  have hT : IsCompact T := compact_error_level hcont (-E)
  have hd : Disjoint S T := Set.disjoint_left.2 fun x hxS hxT => by linarith [hxS.2, hxT.2]
  have hUnion {x : ℝ} (hx : x ∈ K) (he : |e x| = E) : x ∈ S ∪ T :=
    ((abs_eq hE).1 he).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  by_cases hpos : AlternatingChain S T (n + 1)
  · obtain ⟨x, hx⟩ := equioscillates_of_chain (S := S) (T := T) (σ := 1) hp (Or.inl rfl)
      (fun y hy => ⟨hy.1, by simpa using hy.2⟩) (fun y hy => ⟨hy.1, by simpa using hy.2⟩)
      hbound hpos
    exact ⟨p, E, 1, x, hx⟩
  by_cases hneg : AlternatingChain T S (n + 1)
  · obtain ⟨x, hx⟩ := equioscillates_of_chain (S := T) (T := S) (σ := -1) hp (Or.inr rfl)
      (fun y hy => ⟨hy.1, by simpa using hy.2⟩) (fun y hy => ⟨hy.1, by simpa using hy.2⟩)
      hbound hneg
    exact ⟨p, E, -1, x, hx⟩
  have hne : (S ∪ T).Nonempty := by
    by_contra! hn
    exact hbest p hp fun y hy => (hbound y hy).lt_of_ne fun h => (hn ▸ hUnion hy h :)
  obtain ⟨z, hz⟩ := (hS.union hT).exists_isLeast hne
  obtain ⟨q, hq, hqS, hqT⟩ : ∃ q : ℝ[X], q.natDegree ≤ n ∧
      (∀ x ∈ S, 0 < q.eval x) ∧ (∀ x ∈ T, q.eval x < 0) := by
    rcases hz.1 with hzS | hzT
    · obtain ⟨q, hq, hs, ht, _⟩ :=
        sign_polynomial_of_no_chain n hS.isClosed hT.isClosed hd hzS hz hpos
      exact ⟨q, hq, hs, ht⟩
    · obtain ⟨q, hq, ht, hs, _⟩ := sign_polynomial_of_no_chain n hT.isClosed hS.isClosed hd.symm
        hzT (Set.union_comm S T ▸ hz) hneg
      exact ⟨-q, by rwa [natDegree_neg], fun x hx => by simpa using hs x hx,
        fun x hx => by simpa using ht x hx⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  obtain ⟨δ, _, hδ⟩ := exists_step_of_extremal_sign (α := K)
    ⟨K.domRestrict e, continuousOn_iff_continuous_domRestrict.1 hcont⟩ (q.toContinuousMapOn K)
    (fun x => hbound x x.2) fun x hx => by
      change 0 < e x * q.eval (x : ℝ)
      rcases hUnion x.2 hx with hs | ht
      · exact mul_pos (hs.2 ▸ hEpos) (hqS x hs)
      · exact mul_pos_of_neg_of_neg (ht.2 ▸ neg_lt_zero.2 hEpos) (hqT x ht)
  refine (hbest (p + C δ * q) (natDegree_add_le_of_degree_le hp
    ((natDegree_C_mul_le _ _).trans hq)) fun x hx => ?_).elim
  have h := hδ ⟨x, hx⟩
  change |f x - p.eval x - δ * q.eval x| < E at h
  simpa only [eval_add, eval_mul, eval_C, sub_sub] using h

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
