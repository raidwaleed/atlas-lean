# Sequences of assignments that verify a quantified formula

Let $n\ge0$, let $Q_1,\dots,Q_n\in\{\exists,\forall\}$ and let $\psi$ be a CNF formula in the distinct variables $x_1,\dots,x_n$. Let $\Phi=Q_1x_1\cdots Q_nx_n\,\psi$, and call $\Phi$ true if it holds, in the sense of the page on [evaluation](../../../completeness-other-classes/true-quantified-boolean-formulas/eval-qbf.md), with the prefix $(Q_1,x_1),\dots,(Q_n,x_n)$, under some and so under every assignment: the value does not depend on the assignment, as every variable of $\psi$ is bound by the prefix. Call $x_i$ universal if $Q_i=\forall$ and existential if $Q_i=\exists$.

A **verifying sequence** for $\Phi$ is a sequence $\alpha_1,\dots,\alpha_N$, $N\ge1$, of assignments of $0$ and $1$ to $x_1,\dots,x_n$ with the following properties.

1. Every $\alpha_t$ satisfies $\psi$, that is, every clause of $\psi$ has a literal that is true under $\alpha_t$.
2. $\alpha_1$ gives $0$ to every universal variable, and $\alpha_N$ gives $1$ to every universal variable.
3. For $1\le t<N$ there is a universal variable $x_j$ such that $\alpha_t(x_j)=0$ and $\alpha_{t+1}(x_j)=1$; $\alpha_t(x_i)=\alpha_{t+1}(x_i)$ for all $i<j$; and $\alpha_t(x_i)=1$ and $\alpha_{t+1}(x_i)=0$ for all universal $x_i$ with $i>j$.

Nothing is required in 3 for the existential $x_i$ with $i>j$. The formula $\Phi$ is true if and only if it has a verifying sequence.

## Depends on

- [Evaluation of a quantified CNF formula](../../../completeness-other-classes/true-quantified-boolean-formulas/eval-qbf.md), for the truth of a quantified formula

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
