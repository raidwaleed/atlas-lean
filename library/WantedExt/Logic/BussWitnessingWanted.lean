/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.FirstOrder.BoundedArithmetic

@[expose] public section

namespace WantedExt.Logic.BussWitnessingWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.FOL.BoundedArithmetic
open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding (bitEncode)

/-- **Buss's witnessing theorem.** Let $i\ge 0$ and let $\varphi(x,y)$ be a
$\Sigma^b_{i+1}$-formula. If $S^{i+1}_2$ proves $\forall x\,\exists y\,\varphi(x,y)$,
then there is a function $f:\mathbb N\to\mathbb N$ such that $\varphi(x,f(x))$ holds
in $\mathbb N$ for every $x$. The function is computable in polynomial time with an
oracle $O\in\Sigma^p_i$: its binary output length is polynomially bounded in the binary
input length, and a decision problem in $\mathsf P^O$ returns bit $j$ of $f(x)$ on
input the encoded pair $(x,j)$.

There is a formula $\psi(x,y)$ defining the graph of $f$ in $\mathbb N$ for which
$S^{i+1}_2$ proves both $\forall x\,\exists!y\,\psi(x,y)$ and
$\forall x\,\forall y\,(\psi(x,y)\to\varphi(x,y))$. Provability is expressed by
validity in every nonempty model of the theory. When $i=0$, $f$ is computable in
polynomial time without an oracle and $\psi$ can be chosen in $\Sigma^b_1$.

Source: Samuel R. Buss, “Bounded arithmetic and propositional proof complexity,”
in *Logic of Computation* (1997), §2.6, Theorem 6 and Corollary 8. -/
theorem_wanted buss_witnessing (i : ℕ) (φ : BussLanguage.Formula (Fin 2))
    (_hSigma : IsSigmaB (i + 1) φ)
    (_hTotal : ∀ (M : Type) [_s : BussLanguage.Structure M] [_ne : Nonempty M]
        [_model : M ⊨ S2i (i + 1)],
        ∀ x : M, ∃ y : M, Formula.Realize φ ![x, y]) :
    ∃ (f : ℕ → ℕ) (ψ : BussLanguage.Formula (Fin 2)),
      (∃ (O D : DecisionProblem) (p : Polynomial ℕ),
        O ∈ SigmaK i ∧ D ∈ PWithOracle O ∧
        (∀ x : ℕ, (f x).size ≤ p.eval x.size) ∧
        ∀ x j : ℕ, D (bitEncode (x, j)) = (f x).testBit j) ∧
      (∀ x : ℕ, Formula.Realize φ ![x, f x]) ∧
      (∀ x y : ℕ, Formula.Realize ψ ![x, y] ↔ y = f x) ∧
      (∀ (M : Type) [_s : BussLanguage.Structure M] [_ne : Nonempty M]
          [_model : M ⊨ S2i (i + 1)],
          (∀ x : M, ∃! y : M, Formula.Realize ψ ![x, y]) ∧
          ∀ x y : M, Formula.Realize ψ ![x, y] → Formula.Realize φ ![x, y]) ∧
      (i = 0 → IsPolyTime f ∧ IsSigmaB 1 ψ)

end WantedExt.Logic.BussWitnessingWanted
