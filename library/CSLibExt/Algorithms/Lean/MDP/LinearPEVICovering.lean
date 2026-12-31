/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.Analysis.CoveringNumbers
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison
import Mathlib.Tactic

/-!
# Covering numbers of clipped pessimistic value functions

A clipped pessimistic value is a function
$x \mapsto \sup_a \max\{0, \min\{\phi(x, a)^\top w - b \|\phi(x, a)\|_{M^{-1}}, c\}\}$ on the
states, here with $\|w\|_2 \le R$, $0 \le b \le B$ and $M \succeq \lambda I$. The class of these
functions has uniform covering number $N$ at scale $\varepsilon$ with
$\log N \le d \log(1 + 4R/\varepsilon) + d^2 \log(1 + 8 \sqrt{d} B^2 / (\lambda \varepsilon^2))$,
for features of norm at most $1$. Writing $b \|\phi\|_{M^{-1}} = \sqrt{\phi^\top A \phi}$ with
$A = b^2 M^{-1}$, two clipped values differ by at most $\|w - w'\|_2 + \sqrt{\|A - A'\|_F}$, and the
cover comes from a net of the ball of radius $R$ for $w$ and a net of the ball of radius
$\sqrt{d} B^2 / \lambda$ for $A$ in the Frobenius norm.

* `clippedValue`, `clippedClass`: the clipped pessimistic values and their class.
* `uniformCoveringNumber`: the least size of a finite uniform cover by arbitrary real functions,
  or zero when there is no finite cover.
* `posDef_and_dotProduct_inv_mulVec_le`: if $M - \lambda I$ is positive semidefinite with
  $\lambda > 0$, then $M$ is positive definite and $u^\top M^{-1} u \le \|u\|_2^2 / \lambda$.
* `log_uniformCoveringNumber_clippedClass_le`: the class has a finite cover of size its covering
  number $N$, and
  $\log N \le d \log(1 + 4R/\varepsilon) + d^2 \log(1 + 8 \sqrt{d} B^2 / (\lambda \varepsilon^2))$,
  for every cap $c$, $R\ge0$, $\lambda>0$, $\varepsilon>0$ and features of norm at most $1$.

**Reading.** The upper bound is independent of the numbers of states and actions. The centres
may be arbitrary real functions on the state set.

## Implementation notes

Vectors of $\mathbb{R}^d$ are elements of the Euclidean space on the finite index set, and matrices
are arrays on it. The nets come from the volumetric bound for Euclidean balls, carried to sums of
squares on a finite set. For $\lambda>0$, the bound $\|M^{-1}\|_F \le \sqrt d / \lambda$ uses that
$M - \lambda I$ is positive semidefinite: each column $z = M^{-1} e_j$ has
$\|z\|_2^2 \le e_j^\top M^{-1} e_j / \lambda \le 1/\lambda^2$ by the Cauchy–Schwarz inequality for
the positive semidefinite form of $M^{-1}$.

## References

* Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR
  139, supplement, §E.2, (E.9) and Lemma E.3.
* C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
  Function Approximation*, Conference on Learning Theory (COLT 2020), PMLR 125; arXiv:1907.05388v2,
  Lemmas D.5 and D.6.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

variable {S A ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The clipped pessimistic value with parameters $w \in \mathbb{R}^d$, $b \in \mathbb{R}$ and a
$d \times d$ real matrix $M$, with cap $c$, is the function
$x \mapsto \sup_{a \in A} \max\{0, \min\{q(x, a), c\}\}$ on the states, with
$q(x, a) = \phi(x, a)^\top w - b \sqrt{\phi(x, a)^\top M^{-1} \phi(x, a)}$.** Here $S$ and $A$ are
sets, $\iota$ is a finite set with $d$ elements and $\phi : S \times A \to \mathbb{R}^d$ is a
feature map. The family under the supremum is bounded above by $\max\{0, c\}$; the supremum is $0$
when $A$ is empty, and no maximum needs to be attained. The inverse of a singular matrix is $0$ and
the real square root of a negative number is $0$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, (E.9). -/
noncomputable def clippedValue (φ : S × A → EuclideanSpace ℝ ι) (c : ℝ) (w : EuclideanSpace ℝ ι)
    (b : ℝ) (M : Matrix ι ι ℝ) (s : S) : ℝ :=
  ⨆ a : A, max 0 (min (⟪φ (s, a), w⟫_ℝ -
    b * √((φ (s, a) : ι → ℝ) ⬝ᵥ (M⁻¹ *ᵥ (φ (s, a) : ι → ℝ)))) c)

/-- **The class of clipped pessimistic values with radii $R$ and $B$, ridge parameter $\lambda$ and
cap $c$ is the set of the clipped values with parameters $w$, $b$ and $M$ such that $\|w\|_2 \le R$,
$0 \le b \le B$, $M$ is real symmetric and $M - \lambda I$ is positive semidefinite.** Here $S$ and
$A$ are sets, $\iota$ is a finite set with $d$ elements and $\phi : S \times A \to \mathbb{R}^d$ is
a feature map. The last condition says that every eigenvalue of $M$ is at least $\lambda$. The
parameters range over all triples satisfying these constraints, independently of any dataset. The
value uses the supremum over actions.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, (E.9) and Lemma E.3. -/
def clippedClass (φ : S × A → EuclideanSpace ℝ ι) (c R B lam : ℝ) : Set (S → ℝ) :=
  {V | ∃ w b M, ‖w‖ ≤ R ∧ b ∈ Icc 0 B ∧ M.IsHermitian ∧ (M - lam • 1).PosSemidef ∧
    V = clippedValue φ c w b M}

/-- **The uniform covering number of a set $F$ of real functions on $S$ at scale $\varepsilon$ is
the least size $N$ of a finite set $\mathcal{C}$ of real functions on $S$ such that every $V \in F$
has some $W \in \mathcal{C}$ with $|V(x) - W(x)| \le \varepsilon$ at every state $x$.** Here $S$ is
a set. The members of $\mathcal{C}$ need not belong to $F$. For the empty class, $N = 0$, the size
of the empty cover. When no finite cover exists, the empty infimum in the naturals is $0$
by convention.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, Lemma E.3. -/
noncomputable def uniformCoveringNumber (F : Set (S → ℝ)) (ε : ℝ) : ℕ :=
  sInf {n | ∃ C : Finset (S → ℝ), C.card = n ∧ ∀ V ∈ F, ∃ W ∈ C, ∀ s, |V s - W s| ≤ ε}

-- A volumetric net of a ball of functions on a finite set, in sums of squares.
private theorem exists_net {κ : Type*} [Fintype κ] {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ C : Finset (κ → ℝ), (∀ v : κ → ℝ, ∑ k, v k ^ 2 ≤ R ^ 2 →
      ∃ c ∈ C, ∑ k, (v k - c k) ^ 2 ≤ ε ^ 2) ∧
      (C.card : ℝ) ≤ (1 + 2 * R / ε) ^ Fintype.card κ := by
  classical
  obtain ⟨C, -, hcov, hcard⟩ := euclidean_ball_net (m := Fintype.card κ) hR hε
  let e := Fintype.equivFin κ
  refine ⟨C.image fun c k => c (e k), fun v hv => ?_, ?_⟩
  · let x : EuclideanSpace ℝ (Fin (Fintype.card κ)) := WithLp.toLp 2 fun j => v (e.symm j)
    have hsum : ∀ g : κ → ℝ, ∑ j, g (e.symm j) = ∑ k, g k := fun g =>
      e.symm.sum_comp g
    have hx : ‖x‖ ≤ R := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨hR, ?_⟩
      simpa [x, Real.norm_eq_abs, sq_abs, hsum (fun k => v k ^ 2)] using hv
    obtain ⟨c, hc, hd⟩ := hcov x hx
    refine ⟨fun k => c (e k), Finset.mem_image_of_mem _ hc, ?_⟩
    rw [EuclideanSpace.dist_eq] at hd
    have h2 := (Real.sqrt_le_iff.1 hd).2
    have h3 := hsum (fun k => (v k - c (e k)) ^ 2)
    simp only [x, Real.dist_eq, sq_abs, Equiv.apply_symm_apply] at h2 h3
    simpa [h3] using h2
  · exact (Nat.cast_le.2 Finset.card_image_le).trans hcard

/-- **If $M$ is a real square matrix on a finite index set and $M - \lambda I$ is positive
semidefinite for some $\lambda > 0$, then $M$ is positive definite and
$u^\top M^{-1} u \le \|u\|_2^2 / \lambda$ for every vector $u$.** Here $\|u\|_2^2 = u^\top u$,
$I$ is the identity matrix, and positive semidefinite matrices are symmetric.

Source: derived here. -/
theorem posDef_and_dotProduct_inv_mulVec_le {M : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hML : (M - lam • 1).PosSemidef) :
    M.PosDef ∧ ∀ u : ι → ℝ, u ⬝ᵥ (M⁻¹ *ᵥ u) ≤ (u ⬝ᵥ u) / lam := by
  have hpd : M.PosDef := by
    have := (PosDef.one.smul hlam).add_posSemidef hML
    rwa [add_sub_cancel] at this
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  refine ⟨hpd, fun u => ?_⟩
  set N := M⁻¹ with hNdef
  set v := N *ᵥ u with hv
  have hMv : M *ᵥ v = u := by
    rw [hv, hNdef, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have hp : u ⬝ᵥ v = v ⬝ᵥ ((M - lam • 1) *ᵥ v) + lam * (v ⬝ᵥ v) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      hMv, dotProduct_comm]
    ring
  have h0 : 0 ≤ v ⬝ᵥ ((M - lam • 1) *ᵥ v) := by
    simpa using hML.dotProduct_mulVec_nonneg v
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [le_div_iff₀ hlam]
  have hpz : lam * (v ⬝ᵥ v) ≤ u ⬝ᵥ v := by linarith
  have hp0 : 0 ≤ u ⬝ᵥ v := le_trans (mul_nonneg hlam.le hvv) hpz
  rcases hp0.eq_or_lt with h0' | h0'
  · rw [← h0']; simpa using huu
  · have : (u ⬝ᵥ v) ^ 2 * lam ≤ (u ⬝ᵥ u) * (u ⬝ᵥ v) := by nlinarith
    nlinarith

-- For `M` symmetric with `M - λ I` positive semidefinite and `λ > 0`, the entries of `M⁻¹` have
-- `∑ i j, (M⁻¹ i j)² ≤ d / λ²`.
private theorem sum_sq_inv_le {M : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam) (hM : M.IsHermitian)
    (hML : (M - lam • 1).PosSemidef) :
    ∑ i, ∑ j, M⁻¹ i j ^ 2 ≤ Fintype.card ι / lam ^ 2 := by
  obtain ⟨hpd, ha⟩ := posDef_and_dotProduct_inv_mulVec_le hlam hML
  set N := M⁻¹ with hNdef
  have hN : N.PosSemidef := hpd.inv.posSemidef
  have hT : Mᵀ = M := by
    have := hM.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hNT : Nᵀ = N := by rw [hNdef, transpose_nonsing_inv, hT]
  have hsymm : ∀ u v : ι → ℝ, u ⬝ᵥ (N *ᵥ v) = (N *ᵥ u) ⬝ᵥ v := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hNT]
  -- each column `z = N e_j` has `‖z‖² ≤ (e_j ⬝ N e_j) / λ ≤ 1 / λ²`
  have hcol : ∀ j, ∑ i, N i j ^ 2 ≤ 1 / lam ^ 2 := fun j => by
    set u : ι → ℝ := Pi.single j 1
    set z := N *ᵥ u with hz
    have hzz : ∑ i, N i j ^ 2 = z ⬝ᵥ z := by
      simp [hz, u, dotProduct, pow_two]
    have huNu : u ⬝ᵥ (N *ᵥ u) ≤ 1 / lam := by
      have := ha u
      simpa [u, dotProduct_single_one] using this
    have hcs := hN.dotProduct_mulVec_sq_le u z
    rw [hsymm u z] at hcs
    have hzN := ha z
    have hz0 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have huN0 : 0 ≤ u ⬝ᵥ (N *ᵥ u) := by simpa using hN.dotProduct_mulVec_nonneg u
    have hzNz0 : 0 ≤ z ⬝ᵥ (N *ᵥ z) := by simpa using hN.dotProduct_mulVec_nonneg z
    rw [hzz]
    -- `(z ⬝ z)² ≤ (u ⬝ N u)(z ⬝ N z) ≤ (u ⬝ N u)(z ⬝ z) / λ`
    have h1 : (z ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ (N *ᵥ u)) * ((z ⬝ᵥ z) / lam) :=
      hcs.trans (mul_le_mul_of_nonneg_left hzN huN0)
    have h2 : z ⬝ᵥ z ≤ (u ⬝ᵥ (N *ᵥ u)) / lam := by
      rcases hz0.eq_or_lt with h | h
      · rw [← h]; positivity
      · rw [le_div_iff₀ hlam]
        rw [mul_div_assoc', le_div_iff₀ hlam] at h1
        nlinarith
    calc z ⬝ᵥ z ≤ (u ⬝ᵥ (N *ᵥ u)) / lam := h2
      _ ≤ (1 / lam) / lam := div_le_div_of_nonneg_right huNu hlam.le
      _ = 1 / lam ^ 2 := by ring
  calc ∑ i, ∑ j, N i j ^ 2 = ∑ j, ∑ i, N i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : ι, 1 / lam ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = Fintype.card ι / lam ^ 2 := by simp [div_eq_mul_inv]

-- A common nonnegative bound on the pointwise gaps also bounds the gap of the suprema.
private theorem abs_iSup_sub_iSup_le {f g : A → ℝ} {m δ : ℝ} (hf : ∀ a, f a ∈ Icc 0 m)
    (hg : ∀ a, g a ∈ Icc 0 m) (hδ : 0 ≤ δ) (h : ∀ a, |f a - g a| ≤ δ) :
    |(⨆ a, f a) - ⨆ a, g a| ≤ δ := by
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [hδ]
  have bf : BddAbove (range f) := ⟨m, by rintro _ ⟨a, rfl⟩; exact (hf a).2⟩
  have bg : BddAbove (range g) := ⟨m, by rintro _ ⟨a, rfl⟩; exact (hg a).2⟩
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact ciSup_le fun a => by
      have := (abs_sub_le_iff.1 (h a)).1
      linarith [le_ciSup bg a]
  · rw [sub_le_iff_le_add]
    exact ciSup_le fun a => by
      have := (abs_sub_le_iff.1 (h a)).2
      linarith [le_ciSup bf a]

-- The map x ↦ max 0 (min x c) is 1-Lipschitz even for negative c.
private theorem abs_clip_sub_clip_le (x y c : ℝ) :
    |max 0 (min x c) - max 0 (min y c)| ≤ |x - y| := by
  calc |max 0 (min x c) - max 0 (min y c)| ≤ |min x c - min y c| := by
        simpa [max_comm] using abs_max_sub_max_le_abs (min x c) (min y c) 0
    _ ≤ |x - y| := by simpa using abs_min_sub_min_le_max x c y c

-- The real square root is `1/2`-Hölder: `|√p - √q| ≤ √|p - q|`.
private theorem abs_sqrt_sub_sqrt_le (p q : ℝ) : |√p - √q| ≤ √|p - q| := by
  wlog h : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p]; exact this q p (le_of_not_ge h)
  rw [abs_of_nonneg (Real.sqrt_le_sqrt h |> sub_nonneg.2), abs_of_nonneg (sub_nonneg.2 h)]
  rw [sub_le_iff_le_add]
  rcases le_total q 0 with hq | hq
  · rw [Real.sqrt_eq_zero'.2 hq, add_zero]
    exact Real.sqrt_le_sqrt (by linarith)
  · have ha := Real.sq_sqrt (sub_nonneg.2 h)
    have hb := Real.sq_sqrt hq
    have h0 := Real.sqrt_nonneg (p - q)
    have h1 := Real.sqrt_nonneg q
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg h0 h1]

omit [DecidableEq ι] in
-- A quadratic form against a matrix of small entries: `|u ⬝ D u| ≤ ‖u‖² √(∑ D²)`.
private theorem abs_quad_le (u : ι → ℝ) (D : ι → ι → ℝ) :
    |∑ i, ∑ j, u i * D i j * u j| ≤ (∑ i, u i ^ 2) * √(∑ i, ∑ j, D i j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => D p.1 p.2) (fun p => u p.1 * u p.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at hcs
  have e1 : ∑ i, ∑ j, u i * D i j * u j = ∑ i, ∑ j, D i j * (u i * u j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, (u i * u j) ^ 2 = (∑ i, u i ^ 2) ^ 2 := by
    rw [sq (∑ i, u i ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e2] at hcs
  rw [e1, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (Finset.sum_nonneg fun i _ => sq_nonneg (u i)),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

-- The function of the cover for a vector `v` and a square array `D`.
private noncomputable def coverValue (φ : S × A → EuclideanSpace ℝ ι) (c : ℝ) (v : ι → ℝ)
    (D : ι → ι → ℝ) (s : S) : ℝ :=
  ⨆ a : A, max 0 (min ((φ (s, a) : ι → ℝ) ⬝ᵥ v -
    √(∑ i, ∑ j, φ (s, a) i * D i j * φ (s, a) j)) c)

omit [DecidableEq ι] in
-- One action: the penalized estimates of two parameters close in the sense of the nets are close.
private theorem abs_penalized_sub_le {u w v : ι → ℝ} {N D : ι → ι → ℝ} {b ε : ℝ} (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hu : ∑ i, u i ^ 2 ≤ 1) (hw : ∑ i, (w i - v i) ^ 2 ≤ (ε / 2) ^ 2)
    (hD : ∑ i, ∑ j, (b ^ 2 * N i j - D i j) ^ 2 ≤ (ε ^ 2 / 4) ^ 2) :
    |(u ⬝ᵥ w - b * √(∑ i, ∑ j, u i * N i j * u j)) -
      (u ⬝ᵥ v - √(∑ i, ∑ j, u i * D i j * u j))| ≤ ε := by
  have hu0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  -- linear part
  have hlin : |u ⬝ᵥ w - u ⬝ᵥ v| ≤ ε / 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i => w i - v i)
    rw [← dotProduct_sub, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc (u ⬝ᵥ (w - v)) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, (w i - v i) ^ 2 := by
          simpa [dotProduct] using hcs
      _ ≤ 1 * (ε / 2) ^ 2 := mul_le_mul hu hw (Finset.sum_nonneg fun i _ => sq_nonneg _)
          zero_le_one
      _ = (ε / 2) ^ 2 := one_mul _
  -- penalty part
  have hpen : b * √(∑ i, ∑ j, u i * N i j * u j) =
      √(∑ i, ∑ j, u i * (b ^ 2 * N i j) * u j) := by
    have : ∑ i, ∑ j, u i * (b ^ 2 * N i j) * u j = b ^ 2 * ∑ i, ∑ j, u i * N i j * u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  have hdiff : ∑ i, ∑ j, u i * (b ^ 2 * N i j) * u j - ∑ i, ∑ j, u i * D i j * u j =
      ∑ i, ∑ j, u i * (b ^ 2 * N i j - D i j) * u j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hq := abs_quad_le u fun i j => b ^ 2 * N i j - D i j
  have hsq : √(∑ i, ∑ j, (b ^ 2 * N i j - D i j) ^ 2) ≤ ε ^ 2 / 4 :=
    Real.sqrt_le_iff.2 ⟨by positivity, hD⟩
  have hquad : |∑ i, ∑ j, u i * (b ^ 2 * N i j - D i j) * u j| ≤ ε ^ 2 / 4 :=
    hq.trans (by nlinarith [Real.sqrt_nonneg (∑ i, ∑ j, (b ^ 2 * N i j - D i j) ^ 2)])
  have hpen' : |√(∑ i, ∑ j, u i * (b ^ 2 * N i j) * u j) - √(∑ i, ∑ j, u i * D i j * u j)| ≤
      ε / 2 := by
    refine (abs_sqrt_sub_sqrt_le _ _).trans ?_
    rw [hdiff]
    calc √|∑ i, ∑ j, u i * (b ^ 2 * N i j - D i j) * u j| ≤ √((ε / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = ε / 2 := Real.sqrt_sq (by positivity)
  rw [hpen]
  calc _ = |(u ⬝ᵥ w - u ⬝ᵥ v) - (√(∑ i, ∑ j, u i * (b ^ 2 * N i j) * u j) -
        √(∑ i, ∑ j, u i * D i j * u j))| := by congr 1; ring
    _ ≤ |u ⬝ᵥ w - u ⬝ᵥ v| + |√(∑ i, ∑ j, u i * (b ^ 2 * N i j) * u j) -
        √(∑ i, ∑ j, u i * D i j * u j)| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hlin hpen'
    _ = ε := by ring

/-- **Let $S$ and $A$ be sets, $\iota$ a finite set with $d$ elements and
$\phi : S \times A \to \mathbb{R}^d$ a feature map with $\|\phi(x, a)\|_2 \le 1$ everywhere. For
every real cap $c$ and real $B$, every $R \ge 0$, $\lambda > 0$ and $\varepsilon > 0$, the class of
clipped pessimistic values with radii $R$ and $B$, ridge parameter $\lambda$ and cap $c$ has a
finite cover at scale $\varepsilon$ of size its uniform covering number $N$, and
$\log N \le d \log(1 + 4R/\varepsilon) + d^2 \log(1 + 8 \sqrt{d} B^2 / (\lambda \varepsilon^2))$.**
Here $\log$ is the natural logarithm, with $\log 0 = 0$. The bound does not depend on the cap; for
$B < 0$ the class is empty and $N = 0$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, supplement, §E.2, (E.9) and Lemma E.3; C. Jin, Z. Yang, Z. Wang and M. I.
Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, Conference
on Learning Theory (COLT 2020), PMLR 125; arXiv:1907.05388v2, Lemmas D.5 and D.6, p. 28. -/
theorem log_uniformCoveringNumber_clippedClass_le {φ : S × A → EuclideanSpace ℝ ι}
    (hφ : ∀ xa, ‖φ xa‖ ≤ 1) (c : ℝ) {R B lam ε : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hε : 0 < ε) :
    (∃ C : Finset (S → ℝ), C.card = uniformCoveringNumber (clippedClass φ c R B lam) ε ∧
        ∀ V ∈ clippedClass φ c R B lam, ∃ W ∈ C, ∀ s, |V s - W s| ≤ ε) ∧
      Real.log (uniformCoveringNumber (clippedClass φ c R B lam) ε) ≤
        Fintype.card ι * Real.log (1 + 4 * R / ε) +
          Fintype.card ι ^ 2 * Real.log (1 + 8 * √(Fintype.card ι) * B ^ 2 / (lam * ε ^ 2)) := by
  classical
  set d := Fintype.card ι
  set F := clippedClass φ c R B lam
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε ^ 2 / 4 := by positivity
  have hR2 : 0 ≤ √(d : ℝ) * B ^ 2 / lam := by positivity
  obtain ⟨C1, hC1, hcard1⟩ := exists_net (κ := ι) hR hε2
  obtain ⟨C2, hC2, hcard2⟩ := exists_net (κ := ι × ι) hR2 hε4
  let C : Finset (S → ℝ) :=
    (C1 ×ˢ C2).image fun p => coverValue φ c p.1 (fun i j => p.2 (i, j))
  -- the cover property
  have hcov : ∀ V ∈ F, ∃ W ∈ C, ∀ s, |V s - W s| ≤ ε := by
    rintro V ⟨w, b, M, hw, hb, hM, hML, rfl⟩
    have hN := sum_sq_inv_le hlam hM hML
    have hw' : ∑ i, (w i) ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hw 2
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    obtain ⟨c1, hc1, hd1⟩ := hC1 (fun i => w i) hw'
    have hv2 : ∑ p : ι × ι, (b ^ 2 * M⁻¹ p.1 p.2) ^ 2 ≤ (√(d : ℝ) * B ^ 2 / lam) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hb4 : b ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hb.1 hb.2 4
      calc ∑ i, ∑ j, (b ^ 2 * M⁻¹ i j) ^ 2 = b ^ 4 * ∑ i, ∑ j, M⁻¹ i j ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ B ^ 4 * (d / lam ^ 2) :=
            mul_le_mul hb4 hN (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              sq_nonneg _) (by positivity)
        _ = (√(d : ℝ) * B ^ 2 / lam) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    obtain ⟨c2, hc2, hd2⟩ := hC2 (fun p => b ^ 2 * M⁻¹ p.1 p.2) hv2
    refine ⟨coverValue φ c c1 (fun i j => c2 (i, j)),
      Finset.mem_image.2 ⟨(c1, c2), Finset.mem_product.2 ⟨hc1, hc2⟩, rfl⟩, fun s => ?_⟩
    have hclip : ∀ y : ℝ, max 0 (min y c) ∈ Icc 0 (max 0 c) := fun y =>
      ⟨le_max_left _ _, max_le_max le_rfl (min_le_right _ _)⟩
    refine abs_iSup_sub_iSup_le (fun a => hclip _) (fun a => hclip _) hε.le fun a => ?_
    refine (abs_clip_sub_clip_le _ _ c).trans ?_
    have hu : ∑ i, (φ (s, a) : ι → ℝ) i ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hφ (s, a)) 2
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hd2' : ∑ i, ∑ j, (b ^ 2 * M⁻¹ i j - c2 (i, j)) ^ 2 ≤ (ε ^ 2 / 4) ^ 2 := by
      have := hd2
      rw [Fintype.sum_prod_type] at this
      exact this
    have key := abs_penalized_sub_le (u := (φ (s, a) : ι → ℝ)) (w := fun i => w i) hb.1 hε.le hu
      hd1 hd2'
    have hinner : ⟪φ (s, a), w⟫_ℝ = (φ (s, a) : ι → ℝ) ⬝ᵥ fun i => w i := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hquad : (φ (s, a) : ι → ℝ) ⬝ᵥ (M⁻¹ *ᵥ (φ (s, a) : ι → ℝ)) =
        ∑ i, ∑ j, φ (s, a) i * M⁻¹ i j * φ (s, a) j := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, hquad]
    exact key
  -- the least size of a cover
  have hmem : ∃ C' : Finset (S → ℝ), C'.card = C.card ∧ ∀ V ∈ F, ∃ W ∈ C', ∀ s, |V s - W s| ≤ ε :=
    ⟨C, rfl, hcov⟩
  have hne : {n | ∃ C' : Finset (S → ℝ), C'.card = n ∧ ∀ V ∈ F, ∃ W ∈ C', ∀ s,
      |V s - W s| ≤ ε}.Nonempty := ⟨_, hmem⟩
  refine ⟨Nat.sInf_mem hne, ?_⟩
  have hle : uniformCoveringNumber F ε ≤ C.card := Nat.sInf_le hmem
  have hCcard : (C.card : ℝ) ≤ (1 + 4 * R / ε) ^ d *
      (1 + 8 * √(d : ℝ) * B ^ 2 / (lam * ε ^ 2)) ^ (d ^ 2) := by
    have h1 : (C.card : ℝ) ≤ (C1.card : ℝ) * C2.card := by
      rw [← Nat.cast_mul, ← Finset.card_product]
      exact Nat.cast_le.2 Finset.card_image_le
    have e1 : 1 + 2 * R / (ε / 2) = 1 + 4 * R / ε := by field_simp; ring
    have e2 : 1 + 2 * (√(d : ℝ) * B ^ 2 / lam) / (ε ^ 2 / 4) =
        1 + 8 * √(d : ℝ) * B ^ 2 / (lam * ε ^ 2) := by field_simp; ring
    rw [e1] at hcard1
    rw [e2, Fintype.card_prod, ← sq] at hcard2
    exact h1.trans (mul_le_mul hcard1 hcard2 (Nat.cast_nonneg _) (by positivity))
  have hA1 : 0 ≤ Real.log (1 + 4 * R / ε) := Real.log_nonneg (by
    have : 0 ≤ 4 * R / ε := by positivity
    linarith)
  have hA2 : 0 ≤ Real.log (1 + 8 * √(d : ℝ) * B ^ 2 / (lam * ε ^ 2)) := Real.log_nonneg (by
    have : 0 ≤ 8 * √(d : ℝ) * B ^ 2 / (lam * ε ^ 2) := by positivity
    linarith)
  rcases Nat.eq_zero_or_pos (uniformCoveringNumber F ε) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  calc Real.log (uniformCoveringNumber F ε) ≤ Real.log ((1 + 4 * R / ε) ^ d *
        (1 + 8 * √(d : ℝ) * B ^ 2 / (lam * ε ^ 2)) ^ (d ^ 2)) :=
        Real.log_le_log (Nat.cast_pos.2 hpos) ((Nat.cast_le.2 hle).trans hCcard)
    _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring

end Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI
