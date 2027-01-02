/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Domains.Biology.Ecology.StructuredEcologicalMaps

variable {m : ℕ}

/-- **Population coordinates.** With $n_i$ classes for species $i$, an array
with entries in $R$ belongs to $\prod_{i=1}^m R^{n_i}$. Taking nonnegative
real entries gives the population cone; taking real entries gives its ambient
vector space. -/
abbrev ClassArray (n : Fin m → ℕ) (R : Type*) :=
  (i : Fin m) → Fin (n i) → R

/-- **Demographic blocks.** At each population state $x$, the family specifies
one nonnegative $n_i$ by $n_i$ matrix $A_i(x)$ for each species $i$. -/
abbrev Blocks (n : Fin m → ℕ) :=
  ClassArray n ℝ≥0 → (i : Fin m) → Matrix (Fin (n i)) (Fin (n i)) ℝ≥0

variable {n : Fin m → ℕ}

/-- **Population update.** The new state is given by row-vector multiplication:
$\Phi_A(x)^i=x^i A_i(x)$ for each species $i$. -/
def step (A : Blocks n) (x : ClassArray n ℝ≥0) : ClassArray n ℝ≥0 :=
  fun i => Matrix.vecMul (x i) (A x i)

/-- **Structured population model.** Each block $A_i$ is continuous and has,
at every state, the zero pattern of a fixed nonnegative matrix $P_i$ for which
some positive power is strictly positive entrywise. The set $S$ is compact,
and every orbit belongs to $S$ at all sufficiently large times. -/
def IsModel (A : Blocks n) (S : Set (ClassArray n ℝ≥0)) : Prop :=
  (∀ i, Continuous (fun x => A x i)) ∧
  (∀ i, ∃ P : Matrix (Fin (n i)) (Fin (n i)) ℝ≥0,
    (∃ q : ℕ, 0 < q ∧ ∀ j k, 0 < (P ^ q) j k) ∧
    ∀ (x : ClassArray n ℝ≥0) (j k : Fin (n i)), (A x i j k = 0 ↔ P j k = 0)) ∧
  IsCompact S ∧
  ∀ x : ClassArray n ℝ≥0, ∃ t₀ : ℕ, ∀ t ≥ t₀, ((step A)^[t]) x ∈ S

/-- **Extinction set.** The boundary of interest is
$S_0=\{x:\prod_{i=1}^m(\sum_j x^{ij})=0\}$, the states in which at least one
species has total abundance zero. -/
def extinction (n : Fin m → ℕ) : Set (ClassArray n ℝ≥0) :=
  {x | (∏ i, (∑ j, x i j)) = 0}

/-- **Isolating neighborhood relative to a space.** In the topology of the
phase space, $N\subseteq D$ is compact and is a neighborhood of each point of
$M$ relative to $D$. The set $M\subseteq N$ is compact, satisfies $f(M)=M$,
and contains every $K\subseteq N$ satisfying $f(K)=K$. -/
def Isolates {X : Type*} [_top : TopologicalSpace X]
    (f : X → X) (D N M : Set X) : Prop :=
  IsCompact M ∧ IsCompact N ∧ M ⊆ N ∧ N ⊆ D ∧
  (∀ x ∈ M, N ∈ 𝓝[D] x) ∧ f '' M = M ∧
  ∀ K : Set X, K ⊆ N → f '' K = K → K ⊆ M

/-- **Mean species growth rate.** Set $X_k=\Phi_A^k(x)$ and take the ordered
product $Q_t=A_i(X_0)\cdots A_i(X_{t-1})$, with $Q_0$ the identity. Then
$r_i(\mu)=\int \limsup_{t\to\infty}(\log\|Q_t\|/t)\,d\mu(x)$, where the
matrix norm is the maximum absolute row sum. -/
def growthRate (A : Blocks n) (μ : Measure (ClassArray n ℝ≥0)) (i : Fin m) : ℝ :=
  ∫ x, (Filter.limsup (fun t : ℕ =>
    let Q : Matrix (Fin (n i)) (Fin (n i)) ℝ≥0 :=
      (List.range t).foldl
        (fun P k => P * A (((step A)^[k]) x) i) 1
    let a : ℝ≥0 := Finset.univ.sup (fun j : Fin (n i) => ∑ k, Q j k)
    Real.log (a : ℝ) / (t : ℝ)) atTop) ∂μ

/-- **Perturbation of a population model.** The blocks $B$ satisfy the model
conditions with absorbing set $T\subseteq N_\delta(S)$, and
$\|A(x)-B(x)\|\leq\delta$ throughout $N_1(S)$. Neighborhoods use the sum of
absolute coordinate differences; the block diagonal matrix norm is the maximum
absolute row sum. -/
def IsPerturbation (A : Blocks n) (S : Set (ClassArray n ℝ≥0)) (δ : ℝ)
    (B : Blocks n) (T : Set (ClassArray n ℝ≥0)) : Prop :=
  let near (r : ℝ) (x : ClassArray n ℝ≥0) : Prop :=
    ∃ y ∈ S, (∑ i, ∑ j, |(x i j : ℝ) - (y i j : ℝ)|) ≤ r
  IsModel B T ∧ (∀ x ∈ T, near δ x) ∧
  ∀ x, near 1 x → ∀ (i : Fin m) (j : Fin (n i)),
    (∑ k, |(A x i j k : ℝ) - (B x i j k : ℝ)|) ≤ δ

/-- **Robust unsaturation.** A compact neighborhood $N$ in the full population
cone isolates $M\subseteq S_0$, and $W^s_A(M)\subseteq S_0$. For some
$\varepsilon>0$, under every $\delta$-perturbation $B$ with
$0<\delta<\varepsilon$, the same $N$ isolates a continuation $K\subseteq S_0$
with $W^s_B(K)\subseteq S_0$. Here $W^s_B(K)$ consists of the points all of
whose forward orbit accumulation points at times tending to infinity lie in
$K$. -/
def RobustlyUnsaturated (A : Blocks n) (S M : Set (ClassArray n ℝ≥0)) : Prop :=
  let unsaturatedIn (B : Blocks n) (N K : Set (ClassArray n ℝ≥0)) : Prop :=
    Isolates (step B) Set.univ N K ∧ K ⊆ extinction n ∧
    ∀ x : ClassArray n ℝ≥0,
      {y | MapClusterPt y atTop (fun t : ℕ => ((step B)^[t]) x)} ⊆ K →
        x ∈ extinction n
  ∃ N, unsaturatedIn A N M ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ (B : Blocks n) (T : Set (ClassArray n ℝ≥0)),
        IsPerturbation A S δ B T → ∃ K, unsaturatedIn B N K

end Domains.Biology.Ecology.StructuredEcologicalMaps
