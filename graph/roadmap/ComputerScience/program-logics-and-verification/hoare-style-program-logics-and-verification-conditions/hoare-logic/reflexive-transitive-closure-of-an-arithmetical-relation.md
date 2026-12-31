# The reflexive transitive closure of an arithmetical relation is arithmetical

If one step between tuples of integers can be described by a formula of first-order arithmetic, then so can any finite number of steps.

**Setting.** Let $\mathcal N$ be the [language of first-order arithmetic interpreted in $\mathbb Z$](first-order-arithmetic-as-an-assertion-language.md). A relation $S\subseteq\mathbb Z^m$ is *arithmetical* if some formula of $\mathcal N$ with free variables among $m$ distinct variables holds exactly when the values of these variables form a tuple in $S$. For $k\ge1$, a binary relation on $\mathbb Z^k$ is read as a subset of $\mathbb Z^{2k}$. The [reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md) $R^*$ of such a relation $R$ holds of $(d,e)$ when there are $m\ge0$ and $y^{(0)},\dots,y^{(m)}\in\mathbb Z^k$ with $y^{(0)}=d$, $y^{(m)}=e$ and $R(y^{(i)},y^{(i+1)})$ for all $i < m$.

**Lemma.** Let $k\ge1$. If a binary relation $R$ on $\mathbb Z^k$ is arithmetical, then $R^*$ is arithmetical.

## Depends on

- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md)
- [Definition of reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md)

## Proof depends on

- [Uniform arithmetic decoding of finite integer lists](uniform-arithmetic-decoding-of-finite-integer-lists.md): the relation $D(a,b,i,z)$ is defined by one formula, is false when one of $a,b,i$ is negative, decodes at most one $z$ for given $a,b,i$, and every finite list $z_0,\dots,z_m$ of integers is decoded at the indices $0,\dots,m$ by some natural numbers $a,b$; one pair $(a_j,b_j)$ is used for each of the $k$ coordinates.
- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md): quantifiers range over all integers, so $m\ge0$ and $0\le i<m$ are written with $<$ and $=$, as $0<m\vee m=0$ and $(0<i\vee i=0)\wedge i<m$, and $i+1$ is a term.
- [Truth of a finite conjunction](../../../../Logic/first-order-logic/truth-of-a-finite-conjunction.md): $\mathrm{Dec}(\bar a,\bar b,i,y)=\bigwedge_{j}D(a_j,b_j,i,y_j)$ holds exactly when each conjunct holds.
- Substituting the defining formulas of $R$ and of $D$ after renaming their bound variables apart from the free variables of the context, so that no variable is captured; capture-avoiding substitution preserves truth at the supplied term values, and each quantifier over a $k$-tuple abbreviates $k$ quantifiers over single integers (plain text).
- Induction on $i\le m$ for the decoded chain (plain text).

## Expansion

- Formalize the lemma.

## Sources

The lemma is derived here. The reference is background on the use of the coding for while loops.

- G. Winskel, *The Formal Semantics of Programming Languages: An Introduction*, MIT Press, 1993, §7.2 (not read; unverified): the case of while loops in the proof that the assertion language of IMP is expressive, where the states of a loop run are coded with the $\beta$ predicate.
