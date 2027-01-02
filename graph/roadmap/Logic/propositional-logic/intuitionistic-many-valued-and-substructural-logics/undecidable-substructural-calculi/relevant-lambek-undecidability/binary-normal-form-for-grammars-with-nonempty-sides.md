# Binary normal form for grammars with nonempty sides

Let $K$ be an [unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md) with finite terminal alphabet $\Sigma$, finite nonterminal set $N$ and start symbol $S$, all of whose productions $\ell\to r$ have nonempty sides, only nonterminals in $\ell$, and $|\ell|+|r|\ge3$. There is a grammar $H$ over $\Sigma$ with a finite nonterminal set $N'\supseteq N$ and the same start symbol $S$, computed from $K$, such that:

- every production of $H$ has the form $X\to YZ$ or $YZ\to X$, where $X,Y,Z$ are single symbols and only nonterminals occur on the left;
- for all words $u,v$ over $\Sigma\cup N$, $u\Rightarrow_K^*v$ if and only if $u\Rightarrow_H^*v$; in particular $L(H)=L(K)$.

For each production $\rho:X_1\cdots X_m\to Y_1\cdots Y_n$ of $K$ ($m,n\ge1$, $m+n\ge3$), add fresh nonterminals used only for $\rho$, and the following productions.

- *Contraction*, only when $m\ge2$: if $m=2$ there is only the final contraction $X_1X_2\to Z$; if $m\ge3$ there are $X_1X_2\to C_1$, $C_{k-1}X_{k+1}\to C_k$ for $2\le k\le m-2$, and the final contraction $C_{m-2}X_m\to Z$. Here $Z=Y_1$ when $n=1$, and otherwise $Z=Q$, a fresh symbol.
- *Expansion*, only when $n\ge2$, starting from $Q$ when $m\ge2$ and from $X_1$ when $m=1$: if $n=2$ the single step $Q\to Y_1Y_2$ (resp. $X_1\to Y_1Y_2$); if $n\ge3$ the steps $Q\to Y_1R_1$ (resp. $X_1\to Y_1R_1$), $R_{j-1}\to Y_jR_j$ for $2\le j\le n-2$, and $R_{n-2}\to Y_{n-1}Y_n$.
- So when $m=1$ there is no contraction, and when $n=1$ the final contraction produces $Y_1$ and there is no expansion; $m=n=1$ is excluded by $m+n\ge3$.

## Depends on

- [Unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Derivation in an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)
- [Language of an unrestricted grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)
- [Rewriting systems with nonempty sides](../../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md): productions with nonempty sides.

## Proof depends on

- [One rewriting step of a grammar](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/rewrites.md): one step rewrites an occurrence $x\ell y\to xry$ of a left side.
- Preservation: a step $x\ell y\Rightarrow_Kxry$ is simulated by running the contraction and expansion chain of the production on the occurrence of $\ell$ (plain text).
- Reflection: the monoid homomorphism $\pi$ that fixes $\Sigma\cup N$ and maps $C_k\mapsto X_1\cdots X_{k+1}$, $Q\mapsto Y_1\cdots Y_n$ and $R_j\mapsto Y_{j+1}\cdots Y_n$ (for the production that introduced them) maps every production of $H$ to an equality, except one step per production $\rho$: the final contraction when $m\ge2$, and the first expansion step when $m=1$, which it maps to $\rho$ itself. So $\pi$ maps each step of $H$ to at most one step of $K$, whatever the interleaving of chains, and fixes words over $\Sigma\cup N$ (plain text).
- The projection is extended from letters to words by concatenation, a monoid homomorphism (Mathlib, `FreeMonoid.lift`), so it commutes with the contexts $x\,\cdot\,y$ of a rewriting step; and the projected steps, each zero or one step of the original grammar, compose to a derivation (Mathlib, `Relation.ReflTransGen.trans`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
