# Derivations that agree on algebra generators are equal

Let $R$ be a commutative semiring with identity, $A$ a commutative unital $R$-algebra and $M$ an additive commutative monoid equipped with both an $A$-semimodule structure and an $R$-semimodule structure. Let $D_1,D_2:A\to M$ be $R$-linear maps such that for $i=1,2$ and all $a,b\in A$,

$$
D_i(1)=0,\qquad D_i(ab)=a\cdot D_i(b)+b\cdot D_i(a).
$$

Let $T\subseteq A$ generate $A$ as an $R$-algebra: the smallest $R$-subalgebra containing $T$ is $A$. If $D_1(t)=D_2(t)$ for every $t\in T$, then $D_1=D_2$. The set $T$ may be empty if the image of $R$ already equals $A$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.RingTheory.Derivation.Basic`: [derivations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L47-L51 "Derivation"), [ambient assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L60-L66) and [agreement on generators](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L167-L168 "Derivation.ext_of_adjoin_eq_top").
