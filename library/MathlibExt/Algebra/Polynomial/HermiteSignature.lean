/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import MathlibExt.RingTheory.PoincareDuality.Signature
import MathlibExt.LinearAlgebra.Eigenspace.PolynomialPrimaryMapping
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

/-! # Hermite's signature theorem for a univariate polynomial -/

public noncomputable section
namespace Polynomial
namespace HermiteSignature
open Finset Module Function ComplexConjugate
private abbrev A (p : ℝ[X]) := AdjoinRoot p
private abbrev Z (p : ℝ[X]) := ↥(p.aroots ℂ).toFinset
private abbrev T (p : ℝ[X]) := ↥p.roots.toFinset
private abbrev Q (p q : ℝ[X]) := ((Algebra.traceForm ℝ (A p)).compLeft
  (Algebra.lmul ℝ (A p) (AdjoinRoot.mk p q))).toQuadraticMap

private def ev {p : ℝ[X]} (z : Z p) : A p →ₐ[ℝ] ℂ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℂ) z.val
    (mem_aroots.mp (Multiset.mem_toFinset.mp z.property)).2

/-- For a real polynomial $p$ and a real number $x$, the set of complex roots of $p$ contains $x$
exactly when the set of real roots does. Both sets are taken to be empty when $p=0$. -/
private lemma ofReal_mem {p : ℝ[X]} {x : ℝ} :
    (x : ℂ) ∈ (p.aroots ℂ).toFinset ↔ x ∈ p.roots.toFinset := by
  have h := aeval_ofReal (K := ℂ) p x
  simp_all

private def inc {p : ℝ[X]} (t : T p) : Z p := ⟨t.val, ofReal_mem.mpr t.property⟩

private lemma inc_inj {p : ℝ[X]} : Injective (inc (p := p)) :=
  fun _ _ h ↦ Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))

private def realEv {p : ℝ[X]} (t : T p) : A p →ₐ[ℝ] ℝ :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId ℝ ℝ) t.val
    ((isRoot_of_mem_roots (Multiset.mem_toFinset.mp t.property)) : p.eval t.val = 0)

private lemma ev_inc {p : ℝ[X]} (t : T p) (x : A p) : ev (inc t) x = (realEv t x : ℂ) := by
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x; exact aeval_ofReal (K := ℂ) r t.val

private lemma real_or_nonreal {p : ℝ[X]} (z : Z p) : (∃ t : T p, inc t = z) ∨ z.val.im ≠ 0 := by
  obtain ⟨z, hz⟩ := z
  by_cases h : z.im = 0
  · lift z to ℝ using h; exact .inl ⟨⟨z, ofReal_mem.mp hz⟩, rfl⟩
  · exact .inr h

private abbrev mult {p : ℝ[X]} (z : Z p) := (p.aroots ℂ).count z.val

-- This trace is the regular-representation trace, including multiplicities, not the
-- trace of the reduced quotient. Spectral mapping applies to the whole multiplication map.
private lemma trace_eval {p : ℝ[X]} (hp : p.Monic) (x : A p) :
    (Algebra.trace ℝ (A p) x : ℂ) = ∑ z : Z p, (mult z : ℂ) * ev z x := by
  classical
  let := hp.finite_adjoinRoot
  let L := Algebra.lmul ℝ (A p) (AdjoinRoot.root p)
  let b := AdjoinRoot.powerBasis hp.ne_zero
  have char : L.charpoly = p := by
    rw [← LinearMap.charpoly_toMatrix _ b.basis]
    exact (charpoly_leftMulMatrix b).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hp)
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective x
  have e : (aeval L r).baseChange ℂ = aeval (L.baseChange ℂ) (r.map (algebraMap ℝ ℂ)) := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ (A p)) L r).symm
  rw [Algebra.trace_apply, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
  change algebraMap ℝ ℂ (LinearMap.trace ℝ (A p) _) = _
  rw [← LinearMap.trace_baseChange, e, Module.End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits _), Module.End.roots_charpoly_aeval, LinearMap.charpoly_baseChange, char,
    Finset.sum_multiset_map_count, ← Finset.sum_attach]
  simp [mult, eval_map_algebraMap]; rfl

-- Interpolate over C, then average coefficients with their conjugates. This realizes
-- any conjugation-compatible data on the distinct roots by a real polynomial.
private lemma interpolate_real {p : ℝ[X]} (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) :
    ∃ r : ℝ[X], ∀ z : Z p, aeval z.val r = f z.val := by
  classical
  have avg (h : ℂ[X]) : ∃ r : ℝ[X], ∀ z, aeval z r = (h.eval z + conj (h.eval (conj z))) / 2 := by
    induction h using Polynomial.induction_on' with
    | add g h hg hh =>
      obtain ⟨⟨r, hr⟩, s, hs⟩ := hg, hh
      exact ⟨r + s, fun z ↦ by simp only [map_add, eval_add, hr, hs]; ring⟩
    | monomial n c => exact ⟨monomial n c.re, fun z ↦ by
        simp [aeval_monomial, Complex.re_eq_add_conj]; ring⟩
  obtain ⟨r, hr⟩ := avg (Lagrange.interpolate (p.aroots ℂ).toFinset id f)
  refine ⟨r, fun z ↦ ?_⟩
  have node {w : ℂ} (hw : w ∈ (p.aroots ℂ).toFinset) :=
    Lagrange.eval_interpolate_at_node f (v := id) injective_id.injOn hw
  have root := mem_aroots.mp (Multiset.mem_toFinset.mp z.property)
  rw [hr, show eval z.val _ = _ from node z.property, show eval (conj z.val) _ = _ from
    node (Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨root.1, by simp [aeval_conj, root.2]⟩))]
  simp [hf]

private lemma eval_square {p : ℝ[X]} (hp : p.Monic) (q : ℝ[X]) (x : A p) :
    (Q p q x : ℂ) = ∑ z : Z p, (mult z : ℂ) * aeval z.val q * (ev z x) ^ 2 := by
  change (Algebra.trace ℝ (A p) ((AdjoinRoot.mk p q * x) * x) : ℂ) = _
  rw [trace_eval hp]; apply sum_congr rfl; intro z _
  rw [map_mul, map_mul]; change _ * ((aeval z.val q * _) * _) = _; ring

-- Real-coordinate section supported on the real roots. The other directions, including
-- nilpotents and the nonreal residue fields, lie in the kernel of real evaluation.
private lemma section_exists (p : ℝ[X]) : ∃ s : (T p → ℝ) →ₗ[ℝ] A p,
    (∀ v t, realEv t (s v) = v t) ∧ (∀ v (z : Z p), z.val.im ≠ 0 → ev z (s v) = 0) := by
  classical
  have delta (t : T p) : ∃ c : A p, ∀ z : Z p, ev z c = if z.val = t.val then 1 else 0 := by
    obtain ⟨r, hr⟩ := interpolate_real (p := p) (fun z ↦ if z = t.val then 1 else 0) fun z ↦ by
      simp [apply_ite, ← (starRingEnd ℂ).injective.eq_iff (a := z)]
    exact ⟨AdjoinRoot.mk p r, hr⟩
  choose c hc using delta
  refine ⟨Fintype.linearCombination ℝ c, fun v t ↦ Complex.ofReal_injective ?_, fun v z h ↦ ?_⟩
  · rw [← ev_inc]; simp [Fintype.linearCombination_apply, hc, inc]
  · have ne (t : T p) : z.val ≠ t.val := fun ez ↦ h (by simp [ez])
    simp [Fintype.linearCombination_apply, hc, ne]

/-- For a nonzero real polynomial $p$, some unit $h$ of $\mathbb R[X]/(p)$ has value $h(z)$ with
$h(z)^2=-1$ at every nonreal complex root $z$ of $p$. -/
private lemma sign_switch {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ h : A p, IsUnit h ∧ ∀ z : Z p, z.val.im ≠ 0 → (ev z h) ^ 2 = -1 := by
  let f (z : ℂ) : ℂ := if z.im = 0 then 1 else (z.im / |z.im| : ℝ) * Complex.I
  obtain ⟨r, er⟩ := interpolate_real (p := p) f fun z ↦ by
    by_cases h : z.im = 0 <;> simp [f, h, neg_div]
  refine ⟨AdjoinRoot.mk p r, ?_, fun z hz ↦ ?_⟩
  · obtain ⟨a, b, h⟩ := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ ℂ r p).mpr fun z ↦ by
      by_contra! h
      have e := h.1.symm.trans (er ⟨z, Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp, h.2⟩)⟩)
      by_cases hz : z.im = 0 <;> simp [f, hz] at e
    exact .of_mul_eq_one_right (AdjoinRoot.mk p a) (by simpa using congrArg (AdjoinRoot.mk p) h)
  · change (aeval z.val r) ^ 2 = -1
    rw [er]; simp [f, hz, mul_pow, div_pow]
    norm_cast; simp [hz]

private lemma sig_formula {p : ℝ[X]} (hp : p.Monic) (q : ℝ[X]) :
    (sigPos (Q p q) : ℤ) - sigNeg (Q p q) =
      #{x ∈ p.roots.toFinset | 0 < q.eval x} - (#{x ∈ p.roots.toFinset | q.eval x < 0} : ℤ) := by
  classical
  let := hp.finite_adjoinRoot
  let P := Q p q
  let E : A p →ₗ[ℝ] (T p → ℝ) := LinearMap.pi fun t ↦ (realEv t).toLinearMap
  obtain ⟨s, section_eq, section_zero⟩ := section_exists p
  have sec : LeftInverse E s := fun v ↦ by ext t; exact section_eq v t
  let K := E.ker
  let U := s.range
  have zero {y : A p} (hy : y ∈ K) (t : T p) : realEv t y = 0 := congrFun hy t
  have compl : IsCompl U K := by
    simpa [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr sec.injective] using
      LinearMap.isCompl_of_proj (f := s.rangeRestrict ∘ₗ E) (by
        rintro ⟨_, v, rfl⟩; exact Subtype.ext (congrArg s (sec v)))
  have orth (x) (hx : x ∈ U) (y) (hy : y ∈ K) : QuadraticMap.polar P x y = 0 := by
    obtain ⟨v, rfl⟩ := hx
    change P (s v + y) - P (s v) - P y = 0; apply Complex.ofReal_injective
    simp only [Complex.ofReal_sub, Complex.ofReal_zero, P, eval_square hp, ← sum_sub_distrib]
    apply sum_eq_zero; intro z _
    rcases real_or_nonreal z with ⟨t, rfl⟩ | h
    · simp [ev_inc, zero hy]
    · simp [section_zero v z h]
  let w (t : T p) : ℝ := (mult (inc t) : ℝ) * q.eval t.val
  have diag (v) : P (s v) = QuadraticMap.weightedSumSquares ℝ w v := by
    apply Complex.ofReal_injective
    rw [eval_square hp, QuadraticMap.weightedSumSquares_apply, Complex.ofReal_sum]
    refine (Fintype.sum_of_injective inc inc_inj _ _ (fun z hz ↦ ?_) fun t ↦ ?_).symm
    · simp [section_zero v z ((real_or_nonreal z).resolve_left hz)]
    · have er : aeval (inc t).val q = (q.eval t.val : ℝ) := aeval_ofReal (K := ℂ) _ _
      rw [ev_inc, section_eq, er]; simp [w, pow_two, mul_assoc]
  have iso : QuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ w) (P.restrict U) :=
    ⟨⟨LinearEquiv.ofInjective s sec.injective, diag⟩⟩
  obtain ⟨h, unit, hh⟩ := sign_switch hp.ne_zero
  have stable : ∀ x ∈ K, Algebra.lmul ℝ (A p) h x ∈ K := fun x hx ↦ by
    ext t; change realEv t (h * x) = 0; rw [map_mul, zero hx, mul_zero]
  let J := LinearEquiv.ofInjectiveEndo ((Algebra.lmul ℝ (A p) h).restrict stable) fun x y e ↦
    Subtype.ext (unit.mul_right_injective (congrArg Subtype.val e))
  have balance : sigPos (P.restrict K) = sigNeg (P.restrict K) :=
    QuadraticForm.sigPos_eq_sigNeg_of_map_eq_mul_of_neg J neg_one_lt_zero fun x ↦ by
      change P (h * x.val) = -1 * P x.val; apply Complex.ofReal_injective
      rw [neg_one_mul, Complex.ofReal_neg, eval_square hp, eval_square hp, ← sum_neg_distrib]
      apply sum_congr rfl; intro z _; rw [map_mul, mul_pow]
      rcases real_or_nonreal z with ⟨t, rfl⟩ | zn
      · simp [ev_inc, zero x.property]
      · rw [hh z zn]; ring
  have wp (t : T p) : 0 < (mult (inc t) : ℝ) := by
    exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (inc t).property)
  have wpos (t) : 0 < w t ↔ 0 < q.eval t.val := mul_pos_iff_of_pos_left (wp t)
  have wneg (t) : w t < 0 ↔ q.eval t.val < 0 := smul_neg_iff_of_pos_left (wp t)
  have card (f : ℝ → Prop) [DecidablePred f] :
      {t : T p | f t.val}.ncard = #{x ∈ p.roots.toFinset | f x} := by
    rw [Set.ncard_eq_toFinset_card']; simp [univ_eq_attach, filter_attach f]
  change (sigPos P : ℤ) - sigNeg P = _
  rw [QuadraticForm.sigPos_eq_add_of_isCompl compl orth,
    QuadraticForm.sigNeg_eq_add_of_isCompl compl orth, balance, ← iso.sigPos_eq, ← iso.sigNeg_eq,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    ← card, ← card]
  simp [wpos, wneg]

end HermiteSignature

open Finset in
/-- **Hermite's signature theorem.** Let $p$ be a monic real polynomial and $q$ any real
polynomial. On $A=\mathbb R[X]/(p)$ take the symmetric form $B(u,v)=\operatorname{Tr}(quv)$,
where the trace is that of multiplication on $A$. Its signature (positive index minus negative
index) is the number of distinct real roots of $p$ where $q>0$ minus the number where $q<0$.
Repeated factors are allowed; roots where $q=0$ contribute nothing.

Source: T. Ayyildiz Akoglu and A. Szanto, *Certified Hermite matrices from approximate roots*,
J. Symbolic Comput. 117, 101–118, [DOI](https://doi.org/10.1016/j.jsc.2022.12.001), read in
[arXiv:2110.10313v1](https://arxiv.org/pdf/2110.10313v1), §2, Definition 2.3, p. 4, and
Theorem 2.7, p. 5, specialized to one variable. They credit the univariate theorem to
Hermite [16] (not read). The constant case $p=1$ is also proved here. -/
theorem hermite_traceForm_signature (p q : ℝ[X]) (hp : p.Monic) :
    let B := (Algebra.traceForm ℝ (AdjoinRoot p)).compLeft
      (Algebra.lmul ℝ (AdjoinRoot p) (AdjoinRoot.mk p q))
    let Q := B.toQuadraticMap
    (sigPos Q : ℤ) - sigNeg Q =
      #{x ∈ p.roots.toFinset | 0 < q.eval x} - (#{x ∈ p.roots.toFinset | q.eval x < 0} : ℤ) := by
  exact HermiteSignature.sig_formula hp q

end Polynomial
