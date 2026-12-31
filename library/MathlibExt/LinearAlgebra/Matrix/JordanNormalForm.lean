/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Basis
import MathlibExt.LinearAlgebra.Matrix.CofactorSpectralProjector

/-!
# Jordan normal form

This file proves that a finite square matrix over a field has a Jordan normal form whenever its
characteristic polynomial splits.  The proof first constructs Jordan-chain bases for nilpotent
endomorphisms, then applies that construction on the maximal generalized eigenspaces.
-/

@[expose] public section

open Module
open scoped BigOperators

universe v

variable {K : Type*} [Field K]

open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace LinearMap

/-- **Matrix of an endomorphism on a Jordan chain.** Let $V$ be a vector space over a field $K$,
let $f$ be a linear endomorphism of $V$, let $\mu \in K$, and let $b_0, \dots, b_d$ be a basis of
$V$ such that $f(b_0) = \mu b_0$ and $f(b_{j+1}) = \mu b_{j+1} + b_j$ for every $j < d$. Then the
matrix of $f$ with respect to the basis $(b_0, \dots, b_d)$ is the Jordan block of size $d + 1$
with eigenvalue $\mu$. -/
theorem toMatrix_eq_jordanBlock
    {V : Type*} [AddCommGroup V] [Module K V]
    (d : ℕ) (b : Basis (Fin (d + 1)) K V) (f : Module.End K V) (μ : K)
    (hzero : f (b 0) = μ • b 0)
    (hsucc : ∀ j : Fin d, f (b j.succ) = μ • b j.succ + b j.castSucc) :
    LinearMap.toMatrix b b f = jordanBlock (d + 1) μ := by
  ext i j
  refine Fin.cases ?_ (fun q => ?_) j
  · simp [LinearMap.toMatrix_apply, hzero, jordanBlock, Finsupp.single_apply, eq_comm]
  · simp [LinearMap.toMatrix_apply, hsucc, jordanBlock, Finsupp.single_apply, Fin.ext_iff]
    grind

/-- **Matrix of an endomorphism on a basis of Jordan chains.** Let $V$ be a vector space over a
field $K$, let $f$ be a linear endomorphism of $V$, and let $\iota$ be a finite set. For each
$i \in \iota$ let $d_i \in \mathbb{N}$ and $\mu_i \in K$, and let $(b_{i,r})$, indexed by
$i \in \iota$ and $0 \le r \le d_i$, be a basis of $V$ such that $f(b_{i,0}) = \mu_i b_{i,0}$ and
$f(b_{i,j+1}) = \mu_i b_{i,j+1} + b_{i,j}$ for every $i \in \iota$ and every $j < d_i$. Then the
matrix of $f$ with respect to $b$ is the block-diagonal matrix whose $i$-th diagonal block is the
Jordan block of size $d_i + 1$ with eigenvalue $\mu_i$. -/
theorem toMatrix_eq_blockDiagonal_jordanBlock
    {V ι : Type*} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K V) (f : Module.End K V) (μ : ι → K)
    (hzero : ∀ i, f (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩)
    (hsucc : ∀ i (j : Fin (d i)),
      f (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) :
    LinearMap.toMatrix b b f =
      Matrix.blockDiagonal' (fun i ↦ jordanBlock (d i + 1) (μ i)) := by
  classical
  ext ⟨i, r⟩ ⟨j, q⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.blockDiagonal'_apply_eq]
    refine Fin.cases ?_ (fun t ↦ ?_) q
    · simp [LinearMap.toMatrix_apply, hzero, jordanBlock, Finsupp.single_apply, eq_comm]
    · simp [LinearMap.toMatrix_apply, hsucc, jordanBlock, Finsupp.single_apply, Fin.ext_iff]
      grind
  · refine Fin.cases ?_ (fun t ↦ ?_) q <;>
      simp [LinearMap.toMatrix_apply, hzero, hsucc, Matrix.blockDiagonal'_apply, hij]

end LinearMap

private theorem jordan_sumExtend_inl
    {V ι : Type*} [AddCommGroup V] [Module K V]
    (c : ι → V) (hc : LinearIndependent K c) (i : ι) :
    Basis.sumExtend hc (Sum.inl i) = c i := by
  simp [Basis.sumExtend]
  rfl

private theorem jordan_liftedChains_linearIndependent
    {V W ι : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Finite ι] (d : ι → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K W)
    (F : V →ₗ[K] W) (E : W →ₗ[K] V) (hE : E.ker = ⊥)
    (c : (Σ i, Fin (d i + 1 + 1)) → V)
    (hc0 : ∀ i, F (c ⟨i, 0⟩) = 0)
    (hcs : ∀ i (j : Fin (d i + 1)), F (c ⟨i, j.succ⟩) = b ⟨i, j⟩)
    (hc0' : ∀ i, c ⟨i, 0⟩ = E (b ⟨i, 0⟩)) :
    LinearIndependent K c := by
  let _ := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro a ha
  -- Applying F isolates the successor coefficients, leaving only the chain bottoms to check.
  have himage : ∑ p : Σ i, Fin (d i + 1), a ⟨p.1, p.2.succ⟩ • b p = 0 := by
    have h := congrArg F ha
    simpa [Fintype.sum_sigma, Fin.sum_univ_succ (n := d _ + 1), hc0, hcs] using h
  have hsucc (i) (j : Fin (d i + 1)) : a ⟨i, j.succ⟩ = 0 :=
    Fintype.linearIndependent_iff.mp b.linearIndependent (fun p => a ⟨p.1, p.2.succ⟩) himage ⟨i, j⟩
  have hbottomLI : LinearIndependent K (fun i => E (b ⟨i, 0⟩)) :=
    (b.linearIndependent.comp (fun i => ⟨i, 0⟩) fun i j h => (Sigma.ext_iff.mp h).1).map' E hE
  have hzero := Fintype.linearIndependent_iff.mp hbottomLI (fun i => a ⟨i, 0⟩) (by
    simpa [Fintype.sum_sigma, Fin.sum_univ_succ (n := d _ + 1), hsucc, hc0'] using ha)
  rintro ⟨i, j⟩
  exact Fin.cases (hzero i) (hsucc i) j

private theorem jordan_nilpotentRangeStep
    {V ι : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite ι]
    (f : Module.End K V) (d : ι → ℕ)
    (b : Basis (Σ i, Fin (d i + 1)) K f.range)
    (hz : ∀ i, f (b ⟨i, 0⟩) = 0)
    (hs : ∀ i (j : Fin (d i)), f (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) :
    ∃ (ι' : Type v) (_ : Fintype ι') (d' : ι' → ℕ)
      (b' : Basis (Σ i, Fin (d' i + 1)) K V),
      (∀ i, f (b' ⟨i, 0⟩) = 0) ∧
        ∀ i (j : Fin (d' i)), f (b' ⟨i, j.succ⟩) = b' ⟨i, j.castSucc⟩ := by
  let _ := Fintype.ofFinite ι
  -- Prolong every chain by a preimage of its last vector.
  choose y hy using fun i => (b ⟨i, Fin.last (d i)⟩).2
  let c : (Σ i, Fin (d i + 1 + 1)) → V := fun p =>
    Fin.lastCases (y p.1) (fun q => (b ⟨p.1, q⟩ : V)) p.2
  have hcb (i) (q : Fin (d i + 1)) : c ⟨i, q.castSucc⟩ = b ⟨i, q⟩ := by
    simp only [c, Fin.lastCases_castSucc]
  have hcs (i) (q : Fin (d i + 1)) : f (c ⟨i, q.succ⟩) = b ⟨i, q⟩ := by
    refine Fin.lastCases ?_ (fun q => ?_) q
    · simp only [Fin.succ_last, c, Fin.lastCases_last, hy]
    · rw [Fin.succ_castSucc, hcb, hs]
  have hc0' (i) : c ⟨i, 0⟩ = b ⟨i, 0⟩ := hcb i 0
  have hc0 (i) : f (c ⟨i, 0⟩) = 0 := by rw [hc0', hz]
  have hc : LinearIndependent K c :=
    jordan_liftedChains_linearIndependent d b f.rangeRestrict f.range.subtype
      (by simp) c (fun i => Subtype.ext (hc0 i)) (fun i j => Subtype.ext (hcs i j)) hc0'
  -- Correct the added basis vectors so that `f` kills them.
  let B := Basis.sumExtend hc
  let J := Basis.sumExtendIndex hc
  let g : f.range →ₗ[K] V := b.constr K fun p => c ⟨p.1, p.2.succ⟩
  have hfg (x : f.range) : f (g x) = x :=
    LinearMap.congr_fun (f := f ∘ₗ g) (g := f.range.subtype)
      (b.ext fun p => (congrArg f (b.constr_basis K _ p)).trans (hcs p.1 p.2)) x
  let w : ((Σ i, Fin (d i + 1 + 1)) ⊕ J) → V :=
    Sum.elim c fun j => B (Sum.inr j) - g (f.rangeRestrict (B (Sum.inr j)))
  have hgmem (x : f.range) : g x ∈ Submodule.span K (Set.range w) := by
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, g, Basis.constr_basis]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inl ⟨p.1, p.2.succ⟩, rfl⟩)
  have hwspan : ⊤ ≤ Submodule.span K (Set.range w) := by
    rw [← B.span_eq]
    apply Submodule.span_le.2
    rintro _ ⟨p | j, rfl⟩
    · rw [jordan_sumExtend_inl c hc p]
      exact Submodule.subset_span ⟨Sum.inl p, rfl⟩
    · rw [← sub_add_cancel (B (Sum.inr j)) (g (f.rangeRestrict (B (Sum.inr j))))]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩) (hgmem _)
  let _ : Finite ((Σ i, Fin (d i + 1 + 1)) ⊕ J) := Module.Finite.finite_basis B
  let _ : Finite J := Finite.of_injective _
    (Sum.inr_injective (α := Σ i, Fin (d i + 1 + 1)) (β := J))
  let _ := Fintype.ofFinite J
  let D := basisOfTopLeSpanOfCardEqFinrank w hwspan
    (Module.finrank_eq_card_basis B).symm
  -- Each extra kernel vector is a chain of length one.
  let d' : ι ⊕ J → ℕ := Sum.elim (fun i => d i + 1) (fun _ => 0)
  let e : (Σ q, Fin (d' q + 1)) ≃ ((Σ i, Fin (d i + 1 + 1)) ⊕ J) :=
    (Equiv.sumSigmaDistrib fun q => Fin (d' q + 1)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique J fun _ => Fin 1))
  let b' := D.reindex e.symm
  have hD (q) : b' q = w (e q) := by simp [b', D]
  refine ⟨ι ⊕ J, inferInstance, d', b', ?_, ?_⟩
  · rintro (i | j) <;> rw [hD]
    · exact hc0 i
    · change f (w (Sum.inr j)) = 0
      simp [w, hfg]
  · rintro (i | j) q
    · rw [hD, hD]
      exact (hcs i q).trans (hcb i q).symm
    · exact Fin.elim0 q

private theorem jordan_exists_chainBasis_of_isNilpotent_aux
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ (ι : Type v) (_ : Fintype ι) (d : ι → ℕ)
      (b : Basis (Σ i, Fin (d i + 1)) K V),
      (∀ i, f (b ⟨i, 0⟩) = 0) ∧
        ∀ i (j : Fin (d i)), f (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩ := by
  induction hn : finrank K V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
      subst hn
      rcases (finrank K V).eq_zero_or_pos with hn0 | hnpos
      · have _ : Subsingleton V := Module.finrank_zero_iff.mp hn0
        exact ⟨PEmpty, inferInstance, PEmpty.elim, Basis.empty V, nofun, nofun⟩
      · let _ : Nontrivial V := Module.nontrivial_of_finrank_pos hnpos
        have hmap : Set.MapsTo f f.range f.range := fun x _ => ⟨x, rfl⟩
        have hrange : f.range ≠ ⊤ := fun htop =>
          hf.not_isUnit ((LinearMap.isUnit_iff_range_eq_top f).2 htop)
        obtain ⟨ι, hι, d, b, hz, hs⟩ := ih _ (Submodule.finrank_lt hrange) (f.restrict hmap)
          (Module.End.isNilpotent.restrict hmap hf) rfl
        exact jordan_nilpotentRangeStep f d b (fun i => congrArg Subtype.val (hz i))
          fun i j => congrArg Subtype.val (hs i j)

namespace Module.End

/-- **Jordan chain basis for a nilpotent endomorphism.** Let $V$ be a finite-dimensional vector
space over a field $K$ and let $f$ be a nilpotent linear endomorphism of $V$. Then there are
$k \in \mathbb{N}$, natural numbers $d_0, \dots, d_{k-1}$ and a basis $(b_{i,r})$ of $V$, indexed
by $i < k$ and $0 \le r \le d_i$, such that $f(b_{i,0}) = 0$ and $f(b_{i,j+1}) = b_{i,j}$ for
every $i < k$ and every $j < d_i$, and such that the matrix of $f$ with respect to $b$ is the
block-diagonal matrix whose $i$-th diagonal block is the Jordan block of size $d_i + 1$ with
eigenvalue $0$. -/
theorem exists_jordanBasis_of_isNilpotent
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (b : Basis (Σ i, Fin (d i + 1)) K V),
      (∀ i, f (b ⟨i, 0⟩) = 0) ∧
      (∀ i (j : Fin (d i)), f (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) ∧
      LinearMap.toMatrix b b f =
        Matrix.blockDiagonal' (fun i ↦ jordanBlock (d i + 1) 0) := by
  classical
  obtain ⟨ι, _, d, b, hzero, hsucc⟩ := jordan_exists_chainBasis_of_isNilpotent_aux f hf
  let e := Fintype.equivFin ι
  let d' := d ∘ e.symm
  let b' : Basis (Σ i, Fin (d' i + 1)) K V := b.reindex (Equiv.sigmaCongrLeft' e)
  have hb (i j) : b' ⟨i, j⟩ = b ⟨e.symm i, j⟩ := by simp [b', Equiv.sigmaCongrLeft']
  have hzero' (i) : f (b' ⟨i, 0⟩) = 0 := by rw [hb, hzero]
  have hsucc' (i) (j : Fin (d' i)) : f (b' ⟨i, j.succ⟩) = b' ⟨i, j.castSucc⟩ := by
    rw [hb, hb, hsucc]
  exact ⟨_, d', b', hzero', hsucc', LinearMap.toMatrix_eq_blockDiagonal_jordanBlock d' b' f
    (fun _ ↦ 0) (by simpa using hzero') (by simpa using hsucc')⟩

/-- **Jordan chain basis for an endomorphism with split characteristic polynomial.** Let $V$ be
a finite-dimensional vector space over a field $K$ and let $f$ be a linear endomorphism of $V$
whose characteristic polynomial splits into linear factors over $K$. Then there are
$k \in \mathbb{N}$, natural numbers $d_0, \dots, d_{k-1}$, scalars $\mu_0, \dots, \mu_{k-1} \in K$
and a basis $(b_{i,r})$ of $V$, indexed by $i < k$ and $0 \le r \le d_i$, such that
$f(b_{i,0}) = \mu_i b_{i,0}$ and $f(b_{i,j+1}) = \mu_i b_{i,j+1} + b_{i,j}$ for every $i < k$ and
every $j < d_i$, and such that the matrix of $f$ with respect to $b$ is the block-diagonal matrix
whose $i$-th diagonal block is the Jordan block of size $d_i + 1$ with eigenvalue $\mu_i$. -/
theorem exists_jordanBasis_of_charpoly_splits
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : f.charpoly.Splits) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (μ : Fin k → K)
      (b : Basis (Σ i, Fin (d i + 1)) K V),
      (∀ i, f (b ⟨i, 0⟩) = μ i • b ⟨i, 0⟩) ∧
      (∀ i (j : Fin (d i)),
        f (b ⟨i, j.succ⟩) = μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩) ∧
      LinearMap.toMatrix b b f =
        Matrix.blockDiagonal' (fun i ↦ jordanBlock (d i + 1) (μ i)) := by
  classical
  let S := f.charpoly.roots.toFinset
  let E : S → Submodule K V := fun a ↦ f.maxGenEigenspace (a : K)
  let hsub (a : S) : Set.MapsTo (f - algebraMap K (Module.End K V) (a : K)) (E a) (E a) :=
    f.mapsTo_maxGenEigenspace_of_comm
      (Algebra.mul_sub_algebraMap_commutes f (a : K)) (a : K)
  let N (a : S) : Module.End K (E a) :=
    (f - algebraMap K (Module.End K V) (a : K)).restrict (hsub a)
  have hnil (a : S) : IsNilpotent (N a) := by
    simpa only [N, E, hsub] using
      f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (a : K) (hsub a)
  have hex (a : S) := exists_jordanBasis_of_isNilpotent (N a) (hnil a)
  choose k d b hzeroN hsuccN _ using hex
  let hinter : DirectSum.IsInternal E :=
    (MathlibExt.LinearAlgebra.SpectralProjectors.normalized_cofactor_eq_projector f hf).2.choose
  let e := (Fintype.equivFin (Σ a : S, Fin (k a))).symm
  let d' := fun i ↦ d (e i).1 (e i).2
  let b' : Basis (Σ i, Fin (d' i + 1)) K V := (hinter.collectedBasis b).reindex
    ((Equiv.sigmaCongrLeft (β := fun q : Σ a : S, Fin (k a) ↦ Fin (d q.1 q.2 + 1)) e).trans
      (Equiv.sigmaAssoc fun a (i : Fin (k a)) ↦ Fin (d a i + 1))).symm
  have hb (i j) : b' ⟨i, j⟩ = (b (e i).1 ⟨(e i).2, j⟩ : E (e i).1) := by
    rw [Basis.reindex_apply, DirectSum.IsInternal.collectedBasis_coe]
    rfl
  have hzero' (i) : f (b' ⟨i, 0⟩) = ((e i).1 : K) • b' ⟨i, 0⟩ := by
    rw [hb]
    exact sub_eq_zero.mp (congrArg Subtype.val (hzeroN (e i).1 (e i).2))
  have hsucc' (i) (j : Fin (d' i)) :
      f (b' ⟨i, j.succ⟩) = ((e i).1 : K) • b' ⟨i, j.succ⟩ + b' ⟨i, j.castSucc⟩ := by
    rw [hb, hb]
    exact sub_eq_iff_eq_add'.mp (congrArg Subtype.val (hsuccN (e i).1 (e i).2 j))
  exact ⟨_, d', _, b', hzero', hsucc',
    LinearMap.toMatrix_eq_blockDiagonal_jordanBlock d' b' f _ hzero' hsucc'⟩

end Module.End

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

/--
**Jordan normal form.** Let $A$ be a square matrix over a field $K$, with rows and columns indexed
by a finite set $N$, whose characteristic polynomial splits into linear factors over $K$. Then $A$
is similar to a block-diagonal matrix of Jordan blocks: there are $k \in \mathbb{N}$, positive
integers $s_0, \dots, s_{k-1}$, scalars $\mu_0, \dots, \mu_{k-1} \in K$, an invertible matrix $P$
with rows and columns indexed by $N$, and a bijection $e$ from the set of pairs $(i, r)$ with
$i < k$ and $r < s_i$ onto $N$, such that $A = P J P^{-1}$, where $J$ is the block-diagonal
matrix whose $i$-th diagonal block is the Jordan block of size $s_i$ with eigenvalue $\mu_i$,
with its rows and columns relabelled by $e$.

Proof: Decompose into the maximal generalized eigenspaces (Axler, Linear Algebra Done Right,
4th ed., 8.22), take a Jordan-chain basis of each nilpotent restriction, and collect them as in
the proof of Axler 8.46. The nilpotent case is proved by induction on the range, extending chains
by preimages and adding kernel vectors, as in Wikipedia, "Jordan normal form", section "A proof".

Proves `Wanted` entry `exists_jordan_normal_form_of_splits`.

Sources: Mathlib `docs/undergrad.yaml`, Linear algebra / Structure theory of endomorphisms /
Jordan normal form; R. A. Horn and C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge University
Press (2013), Theorem 3.4.1.
-/
theorem exists_jordan_normal_form_of_splits
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (h : A.charpoly.Splits) :
    ∃ (k : ℕ) (s : Fin k → ℕ) (μ : Fin k → K) (P : Matrix n n K)
      (e : (Σ i, Fin (s i)) ≃ n),
      (∀ i, 0 < s i) ∧ IsUnit P ∧
        A = P * Matrix.reindex e e
          (Matrix.blockDiagonal' (fun i => jordanBlock (s i) (μ i))) * P⁻¹ := by
  classical
  let f := Matrix.toLin' A
  let std := Pi.basisFun K n
  obtain ⟨k, d, μ, b, -, -, hJ⟩ := Module.End.exists_jordanBasis_of_charpoly_splits f
    (by simpa only [f, Matrix.charpoly_toLin'] using h)
  let e : (Σ i, Fin (d i + 1)) ≃ n := b.indexEquiv std
  let bN := b.reindex e
  have hright : std.toMatrix bN * bN.toMatrix std = 1 := Basis.toMatrix_mul_toMatrix_flip std bN
  refine ⟨k, _, μ, std.toMatrix bN, e, fun i ↦ Nat.succ_pos _, .of_mul_eq_one _ hright, ?_⟩
  have hJN : LinearMap.toMatrix bN bN f = Matrix.reindex e e
      (Matrix.blockDiagonal' (fun i ↦ jordanBlock (d i + 1) (μ i))) := by
    ext i j
    simp [← hJ, LinearMap.toMatrix_apply, bN]
  rw [← hJN, Matrix.inv_eq_right_inv hright,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  simp only [f, std, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted
