/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complementary heights of homogeneous interpolation generators

One complex linear constraint at each of several distinct nodes defines a module of
polynomial pairs. A basis adapted to the height filtration gives unique coordinates,
including sharp bounds on the degrees of those coordinates.
-/

open Finset

namespace Polynomial.PairInterpolation

private abbrev R := Polynomial ℂ

private abbrev V := R × R

/-- **Height counts the leading position as well as the leading polynomial degree.**

The height of $(p,q)$ is $\max(2\deg p,2\deg q+1)$, with $\deg 0=-\infty$.
In particular the zero pair has height $-\infty$; a nonzero first (second) leading
coordinate gives even (odd) height.

Source: L. Golinskii and M. Kudryavtsev, *Rational interpolation and mixed inverse spectral
problem for finite CMV matrices*, Journal of Approximation Theory 159 (2009), no. 1, 61–84,
[DOI](https://doi.org/10.1016/j.jat.2008.09.003), read in
[arXiv:0709.2214v1](https://arxiv.org/pdf/0709.2214v1#page=4), Definition 2.1, (2.5)–(2.7),
p. 4. -/
@[expose] public noncomputable def height (v : ℂ[X] × ℂ[X]) : WithBot ℕ :=
  max (v.1.degree + v.1.degree) (v.2.degree + v.2.degree + 1)

private lemma hzero : height 0 = ⊥ := by simp [height]

private lemma hs (a : R) (v : V) : height (a • v) = (a.degree + a.degree) + height v := by
  simp only [height, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, degree_mul, add_max]
  congr 1 <;> ac_rfl

private lemma hneg (v : V) : height (-v) = height v := by simp [height]

/-- The height of a sum of two polynomial pairs is at most the larger of their heights. -/
private lemma hle : IsNonarchimedean height := by
  intro v w
  have double (p q : R) : (p + q).degree + (p + q).degree ≤
      max (p.degree + p.degree) (q.degree + q.degree) := by
    rcases le_max_iff.mp (degree_add_le p q) with h | h
    · exact le_max_of_le_left (add_le_add h h)
    · exact le_max_of_le_right (add_le_add h h)
  refine (max_le_max (double ..) (add_le_add_left (double ..) 1)).trans ?_
  rw [max_add, max_max_max_comm]; rfl

private lemma coeff_height (a : R) (v : V) (k : ℕ) (ha : a ≠ 0) (hv : height v = k) :
    height (a • v) = ↑(2 * a.natDegree + k) := by
  rw [hs, hv, degree_eq_natDegree ha]; norm_cast; omega

private abbrev disc (z a b : ℂ) (v : V) := a * v.1.eval z + b * v.2.eval z

private lemma ds (z a b : ℂ) (f : R) (v : V) : disc z a b (f • v) = f.eval z * disc z a b v := by
  simp [disc, smul_eq_mul]; ring

private lemma da (z a b : ℂ) (v w : V) : disc z a b (v + w) = disc z a b v + disc z a b w := by
  simp [disc]; ring

variable {n : ℕ}

private def fits (z a b : Fin n → ℂ) (t : Finset (Fin n)) (v : V) :=
  ∀ j ∈ t, disc (z j) (a j) (b j) v = 0

/-- **Polynomial pairs satisfying homogeneous interpolation conditions form a module.**

At nodes $z_j$ the equations are $a_jp(z_j)+b_jq(z_j)=0$. Both entries may vanish
at a node: this is a module of pairs, not a collection of everywhere-defined quotients.

Source: L. Golinskii and M. Kudryavtsev, *Rational interpolation and mixed inverse spectral
problem for finite CMV matrices*, Journal of Approximation Theory 159 (2009), no. 1, 61–84,
[DOI](https://doi.org/10.1016/j.jat.2008.09.003), read in
[arXiv:0709.2214v1](https://arxiv.org/pdf/0709.2214v1#page=3), (2.3) and the discussion
on p. 3. The module is defined here without requiring distinct nodes or nonzero rows. -/
@[expose] public noncomputable def solutions (z a b : Fin n → ℂ) :
    Submodule ℂ[X] (ℂ[X] × ℂ[X]) where
  carrier := {v | ∀ j, a j * v.1.eval (z j) + b j * v.2.eval (z j) = 0}
  zero_mem' := by simp
  add_mem' := fun {v w} hv hw j ↦ by
    change disc (z j) (a j) (b j) (v + w) = 0; rw [da]; simp only [disc, hv j, hw j, add_zero]
  smul_mem' := fun c v hv j ↦ by
    change disc (z j) (a j) (b j) (c • v) = 0; rw [ds]; simp only [disc, hv j, mul_zero]

private lemma onto (z a b : Fin n → ℂ) (hz : Function.Injective z)
    (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) (y : Fin n → ℂ) :
    ∃ v : V, ∀ j, disc (z j) (a j) (b j) v = y j := by
  classical
  let p := fun j ↦ if a j = 0 then 0 else y j / a j
  let q := fun j ↦ if a j = 0 then y j / b j else 0
  refine ⟨⟨Lagrange.interpolate univ z p, Lagrange.interpolate univ z q⟩, ?_⟩; intro j
  simp only [disc, Lagrange.eval_interpolate_at_node _ hz.injOn (mem_univ j)]
  by_cases h : a j = 0
  · have hb := (hn j).resolve_left (not_not.mpr h); simp [p, q, h]; field_simp
  · simp [p, q, h]; field_simp

private lemma codim (z a b : Fin n → ℂ) (hz : Function.Injective z) (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) :
    Module.finrank ℂ (V ⧸ (solutions z a b).restrictScalars ℂ) = n := by
  let D : V →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v j ↦ disc (z j) (a j) (b j) v
      map_add' := fun v w ↦ _root_.funext (fun j ↦ da (z j) (a j) (b j) v w)
      map_smul' := fun c v ↦ by ext j; simp [disc, Algebra.smul_def]; ring }
  have eq : D.ker = (solutions z a b).restrictScalars ℂ := by
    ext v; exact ⟨fun h j ↦ congrFun h j, fun h ↦ _root_.funext h⟩
  have surj : Function.Surjective D := fun y ↦ by
    obtain ⟨v, h⟩ := onto z a b hz hn y; exact ⟨v, _root_.funext h⟩
  rw [← eq, (D.quotKerEquivOfSurjective surj).finrank_eq]; simp

private abbrev gen (z a b : Fin n → ℂ) (t : Finset (Fin n)) (r s : V) :=
  ∀ v, fits z a b t v ↔ ∃ A B : R, v = A • r + B • s

private lemma swap {z a b : Fin n → ℂ} {t r s} (hg : gen z a b t r s) : gen z a b t s r := by
  intro v; rw [hg]; constructor <;> rintro ⟨A, B, h⟩ <;> exact ⟨B, A, h.trans (add_comm ..)⟩

private lemma pivot {z a b : Fin n → ℂ} {t i r s k l} (hg : gen z a b t r s)
    (hr : height r = (k : ℕ)) (hs' : height s = (l : ℕ)) (dr : disc (z i) (a i) (b i) r ≠ 0)
    (ord : k < l ∨ disc (z i) (a i) (b i) s = 0) :
    ∃ r' s', gen z a b (insert i t) r' s' ∧ height r' = ↑(k + 2) ∧ height s' = ↑l := by
  let D := disc (z i) (a i) (b i); let c := D s / D r; let g : R := X - C (z i)
  let s' := s - C c • r
  have cs : c * D r = D s := div_mul_cancel₀ _ dr
  have dt : D s' = 0 := by
    change disc _ _ _ (s - C c • r) = 0
    simp only [sub_eq_add_neg, da, ← neg_smul, ds, eval_neg, eval_C]
    linear_combination -cs
  refine ⟨g • r, s', ?_, ?_, ?_⟩
  · intro v; constructor
    · intro hv
      obtain ⟨A, B, e⟩ := (hg v).mp (fun j hj ↦ hv j (mem_insert_of_mem hj))
      have val := hv i (mem_insert_self i t); rw [e, da, ds, ds] at val
      have root : (A + B * C c).eval (z i) = 0 := by
        apply (mul_right_cancel₀ dr); rw [zero_mul, eval_add, eval_mul, eval_C]
        change (_ + _) * D r = 0
        linear_combination val + B.eval (z i) * cs
      obtain ⟨p, hp⟩ := (dvd_iff_isRoot.mpr root : g ∣ A + B * C c)
      exact ⟨p, B, by rw [e]; dsimp only [s']; rw [← mul_smul, mul_comm p g, ← hp]; module⟩
    · rintro ⟨A, B, rfl⟩; intro j hj; rcases mem_insert.mp hj with rfl | ht
      · rw [da, ds, ds, ds, show disc _ _ _ s' = 0 from dt]; simp [g]
      · exact (hg _).mpr ⟨A * g - B * C c, B, by dsimp only [s']; module⟩ j ht
  · rw [coeff_height g r k (X_sub_C_ne_zero _) hr]
    congr 1; rw [show g.natDegree = 1 from natDegree_X_sub_C _]; omega
  · by_cases c0 : c = 0
    · simp [s', c0, hs']
    have kl : k < l := ord.resolve_right fun e ↦ c0 (by simp [c, D, e])
    have small : height (-(C c • r)) < height s := by
      rw [hneg, coeff_height _ _ _ (C_ne_zero.mpr c0) hr, hs', natDegree_C]
      exact_mod_cast (by omega : 2 * 0 + k < l)
    rw [show s' = s + -(C c • r) from sub_eq_add_neg .., hle.add_eq_left_of_lt hneg small, hs']

private lemma reduced (z a b : Fin n → ℂ) (hz : Function.Injective z)
    (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) (t : Finset (Fin n)) :
    ∃ (r s : V) (k l : ℕ), gen z a b t r s ∧ height r = k ∧ height s = l ∧
      k % 2 ≠ l % 2 ∧ k + l = 2 * t.card + 1 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨(1, 0), (0, 1), 0, 1, ?_, by simp [height], by simp [height], by norm_num, by simp⟩
    intro v; constructor
    · intro _; exact ⟨v.1, v.2, by ext <;> simp [smul_eq_mul]⟩
    · intro _; simp [fits]
  | insert i t hi ih =>
    obtain ⟨r, s, k, l, hg, hr, hs', par, num⟩ := ih
    let D := disc (z i) (a i) (b i)
    -- Surjectivity supplies a pair fitting the old nodes with discrepancy one at the new one.
    have someD : D r ≠ 0 ∨ D s ≠ 0 := by
      by_contra! both
      obtain ⟨u, hu⟩ := onto z a b hz hn (Pi.single i 1)
      obtain ⟨A, B, e⟩ := (hg u).mp fun j hj ↦
        (hu j).trans (Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi) _)
      have v := hu i
      rw [e, da, ds, ds, show disc _ _ _ r = 0 from both.1, show disc _ _ _ s = 0 from both.2] at v
      simp at v
    -- Pivot on a nonzero discrepancy of least height.
    wlog cond : D r ≠ 0 ∧ (k < l ∨ D s = 0) generalizing r s k l
    · have order : k < l ∨ l < k := by omega
      exact this s r l k (swap hg) hs' hr par.symm (by omega) someD.symm (by tauto)
    obtain ⟨r', s', gg, e, f⟩ := pivot hg hr hs' cond.1 cond.2
    exact ⟨r', s', k + 2, l, gg, e, f, by omega, by rw [card_insert_of_notMem hi]; omega⟩

private lemma predict {r s : V} {k l : ℕ} (er : height r = k) (es : height s = l)
    (par : k % 2 ≠ l % 2) (A B : R) :
    height (A • r + B • s) = max (A.degree + A.degree + k) (B.degree + B.degree + l) := by
  by_cases a : A = 0
  · subst A; simp [hs, es]
  by_cases b : B = 0
  · subst B; simp [hs, er]
  have ne : height (A • r) ≠ height (B • s) := by
    rw [coeff_height A r k a er, coeff_height B s l b es]
    exact_mod_cast (by omega : 2 * A.natDegree + k ≠ 2 * B.natDegree + l)
  rw [hle.add_eq_max_of_ne hneg ne, hs, hs, er, es]

private lemma coordinates {r s : V} {k l : ℕ} (er : height r = k) (es : height s = l)
    (par : k % 2 ≠ l % 2) :
    Function.Injective (fun c : V ↦ c.1 • r + c.2 • s) := by
  have ker (A B : R) (eq : A • r + B • s = 0) : A = 0 ∧ B = 0 := by
    have h := predict er es par A B; rw [eq, hzero] at h
    simpa using h.symm
  rintro ⟨A, B⟩ ⟨C, D⟩ e
  change A • r + B • s = C • r + D • s at e
  obtain ⟨h, g⟩ := ker (A - C) (B - D) (by linear_combination (norm := module) e)
  exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp g)

private lemma extremal {r s : V} {k l : ℕ} (er : height r = k) (es : height s = l)
    (kl : k < l) (par : k % 2 ≠ l % 2)
    (A B : R) : (A • r + B • s ≠ 0 → ↑k ≤ height (A • r + B • s)) ∧
      (B ≠ 0 → ↑l ≤ height (A • r + B • s)) := by
  have grow {C : R} (hC : C ≠ 0) (m : ℕ) : (m : WithBot ℕ) ≤ C.degree + C.degree + m :=
    le_add_of_nonneg_left (add_nonneg (zero_le_degree_iff.mpr hC) (zero_le_degree_iff.mpr hC))
  rw [predict er es par A B]
  refine ⟨fun nz ↦ ?_, fun b ↦ le_max_of_le_right (grow b l)⟩
  by_cases b : B = 0
  · exact le_max_of_le_left (grow (fun a ↦ nz (by simp [a, b])) k)
  · exact le_max_of_le_right ((WithBot.coe_le_coe.mpr kl.le).trans (grow b l))

private abbrev multiple (r v : V) := ∃ A : R, v = A • r

private abbrev low (K : Submodule R V) (r : V) :=
  r ∈ K ∧ r ≠ 0 ∧ ∀ v ∈ K, v ≠ 0 → height r ≤ height v

private abbrev nextGen (K : Submodule R V) (r s : V) :=
  s ∈ K ∧ ¬multiple r s ∧ ∀ v ∈ K, ¬multiple r v → height s ≤ height v

private lemma lowBasis {K : Submodule R V} {r s : V} {k l : ℕ}
    (gen : ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r + B • s) (er : height r = k) (es : height s = l)
    (kl : k < l) (par : k % 2 ≠ l % 2) : low K r ∧ nextGen K r s := by
  have ic := coordinates er es par
  have rK : r ∈ K := (gen _).mpr ⟨1, 0, by simp⟩
  have sK : s ∈ K := (gen _).mpr ⟨0, 1, by simp⟩
  have rn : r ≠ 0 := by intro e; rw [e, hzero] at er; exact WithBot.bot_ne_coe er
  have notS : ¬multiple r s := by
    rintro ⟨A, e⟩; have := ic (a₁ := ((0, 1) : V)) (a₂ := ((A, 0) : V)) (by simpa using e)
    simpa using congrArg Prod.snd this
  refine ⟨⟨rK, rn, ?_⟩, ⟨sK, notS, ?_⟩⟩
  · intro v hv nz; obtain ⟨A, B, rfl⟩ := (gen _).mp hv; rw [er]
    exact (extremal er es kl par A B).1 nz
  · intro v hv notM; obtain ⟨A, B, rfl⟩ := (gen _).mp hv; rw [es]
    apply (extremal er es kl par A B).2
    rintro rfl; exact notM ⟨A, by simp⟩

/-- A nonzero complex polynomial $A$ is a unit if $\deg A+\deg A+m\le m$ for some natural
number $m$. -/
private lemma isUnit_of_height_le {A : R} {m : ℕ} (hA : A ≠ 0)
    (h : A.degree + A.degree + m ≤ m) : IsUnit A := by
  rw [isUnit_iff_degree_eq_zero]; rw [degree_eq_natDegree hA] at h ⊢
  norm_cast at h ⊢; omega

private lemma replaceBasis {K : Submodule R V} {r s r' s' : V} {k l : ℕ}
    (gen : ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r + B • s) (er : height r = k) (es : height s = l)
    (kl : k < l) (par : k % 2 ≠ l % 2) (hr' : low K r') (hs' : nextGen K r' s') :
    height r' = ↑k ∧ height s' = ↑l ∧ ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r' + B • s' := by
  obtain ⟨hr, hsK⟩ := lowBasis gen er es kl par
  have e1 : height r' = k := (le_antisymm (hr'.2.2 _ hr.1 hr.2.1) (hr.2.2 _ hr'.1 hr'.2.1)).trans er
  obtain ⟨A, B, rfl⟩ := (gen _).mp hr'.1
  obtain rfl : B = 0 := by
    by_contra b; have h := (extremal er es kl par A B).2 b; rw [e1] at h
    exact kl.not_ge (WithBot.coe_le_coe.mp h)
  simp only [zero_smul, add_zero] at hr' hs' e1 ⊢
  obtain ⟨c, rfl⟩ := isUnit_of_height_le (A := A) (fun h ↦ hr'.2.1 (by simp [h]))
    (by rw [← er, ← hs, e1, er])
  -- All minimal choices span the same cyclic submodule, so their second heights agree.
  have same (v) : multiple ((c : R) • r) v ↔ multiple r v := by
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨_, smul_smul ..⟩
    · rintro ⟨f, rfl⟩; exact ⟨f * ↑c⁻¹, by simp [smul_smul]⟩
  have e2 : height s' = l := (le_antisymm (hs'.2.2 _ hsK.1 (fun h ↦ hsK.2.1 ((same _).mp h)))
    (hsK.2.2 _ hs'.1 (fun h ↦ hs'.2.1 ((same _).mpr h)))).trans es
  obtain ⟨T, U, rfl⟩ := (gen _).mp hs'.1
  obtain ⟨d, rfl⟩ := isUnit_of_height_le (A := U) (m := l)
    (fun h ↦ hs'.2.1 ((same _).mpr ⟨T, by simp [h]⟩))
    ((le_max_right ..).trans ((predict er es par T U).ge.trans e2.le))
  refine ⟨e1, e2, fun v ↦ ⟨?_, ?_⟩⟩
  · intro hv; obtain ⟨E, F, rfl⟩ := (gen _).mp hv
    refine ⟨(E - F * ↑d⁻¹ * T) * ↑c⁻¹, F * ↑d⁻¹, ?_⟩
    simp only [smul_add, smul_smul, Units.inv_mul_cancel_right]; module
  · rintro ⟨E, F, rfl⟩; exact K.add_mem (K.smul_mem _ hr'.1) (K.smul_mem _ hs'.1)

/-- **Two generators of complementary heights describe all homogeneous interpolants.**

At $n$ distinct complex nodes impose one nonzero homogeneous linear constraint on
the values of a polynomial pair. Let $K$ be the resulting solution module. For a polynomial
pair $v=(p,q)$, put $H(v)=\max(2\deg p,2\deg q+1)$, with $\deg 0=-\infty$. A minimal
generator $r$ is a nonzero solution of least height. A second generator $s$ has the
least height among solutions that are not polynomial multiples of $r$. Such a pair exists.

For every such choice, the heights $k=H(r)$ and $l=H(s)$ satisfy $k<l$ and $k+l=2n+1$.
Every solution has exactly one expression $Ar+Bs$ with $A,B$ polynomials, and

$$H(Ar+Bs)=\max(2\deg A+k,\;2\deg B+l).$$

Thus $K$ is free of rank two over $\mathbb C[X]$, whereas its codimension inside the
space of polynomial pairs, as a complex vector space, is $n$.

Source: L. Golinskii and M. Kudryavtsev, *Rational interpolation and mixed inverse spectral
problem for finite CMV matrices*, Journal of Approximation Theory 159 (2009), no. 1, 61–84,
[DOI](https://doi.org/10.1016/j.jat.2008.09.003), read in
[arXiv:0709.2214v1](https://arxiv.org/pdf/0709.2214v1#page=9), (2.3), p. 3, Definition 2.1
(2.5)–(2.7), p. 4, and Definition 2.6 and Proposition 2.7, p. 7 (minimal generators and
uniqueness up to a nonzero constant). Definition 2.9 and Theorems 2.10–2.11, pp. 9–11,
give the second generator, the complementary heights and representation (2.22); see its proof
on p. 12. Proposition 2.2, p. 4, states the unequal-height formula for arbitrary scalar
multipliers, but it fails if the higher term has multiplier zero. Here the heights are
compared after multiplication, with zero multipliers handled separately. The explicit
codimension statement and empty-node case are derived here. -/
public theorem complementary_generator_heights {n : ℕ} (z a b : Fin n → ℂ)
    (hz : Function.Injective z) (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) :
    let K := solutions z a b
    let multiple := fun r v : ℂ[X] × ℂ[X] ↦ ∃ A : ℂ[X], v = A • r
    let minimal := fun r ↦ r ∈ K ∧ r ≠ 0 ∧ ∀ v ∈ K, v ≠ 0 → height r ≤ height v
    let second := fun r s ↦ s ∈ K ∧ ¬multiple r s ∧ ∀ v ∈ K, ¬multiple r v → height s ≤ height v
    Module.finrank ℂ ((ℂ[X] × ℂ[X]) ⧸ K.restrictScalars ℂ) = n ∧
      (∃ r s, minimal r ∧ second r s) ∧
      ∀ r s, minimal r → second r s → ∃ k l : ℕ, k < l ∧ k + l = 2 * n + 1 ∧
        height r = k ∧ height s = l ∧
        (∀ v, v ∈ K ↔ ∃! c : ℂ[X] × ℂ[X], v = c.1 • r + c.2 • s) ∧
        ∀ A B : ℂ[X], height (A • r + B • s) =
          max (A.degree + A.degree + k) (B.degree + B.degree + l) := by
  dsimp only
  obtain ⟨r, s, k, l, g, er, es, par, num⟩ := reduced z a b hz hn univ
  wlog lt : k < l generalizing r s k l
  · exact this s r l k (swap g) es er par.symm (by omega) (by omega)
  have gen (v) : v ∈ solutions z a b ↔ ∃ A B : R, v = A • r + B • s := by
    rw [← g]; simp [solutions, fits]
  refine ⟨codim z a b hz hn, ⟨r, s, lowBasis gen er es lt par⟩, ?_⟩
  intro y y' hy hy'
  obtain ⟨ey, ey', gg⟩ := replaceBasis gen er es lt par hy hy'
  refine ⟨k, l, lt, by simpa using num, ey, ey', fun p ↦ ⟨?_, ?_⟩, predict ey ey' par⟩
  · intro hp; obtain ⟨A, B, e⟩ := (gg p).mp hp
    exact ⟨(A, B), e, fun c hc ↦ coordinates ey ey' par (hc.symm.trans e)⟩
  · rintro ⟨c, ec, _⟩; exact (gg p).mpr ⟨c.1, c.2, ec⟩

end Polynomial.PairInterpolation
