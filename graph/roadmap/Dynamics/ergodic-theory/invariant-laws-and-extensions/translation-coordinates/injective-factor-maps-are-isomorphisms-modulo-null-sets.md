# A factor map that is injective on a set of full measure is an isomorphism modulo null sets

Let $X$ and $Y$ be standard Borel spaces, let $T:X\to X$ and $S:Y\to Y$ be Borel maps, and let $\mu$ be a $T$-invariant probability measure on $X$. Let $Q:X\to Y$ be a Borel map with $Q\circ T=S\circ Q$ $\mu$-almost everywhere, and let $\nu=Q_*\mu$. Suppose that $Q$ is injective on a Borel set $X_0\subseteq X$ with $\mu(X_0)=1$.

Then there are Borel sets $X'\subseteq X_0$ and $Y'\subseteq Y$ with the following properties.

1. $\mu(X')=1$ and $\nu(Y')=1$.
2. $T(X')\subseteq X'$ and $S(Y')\subseteq Y'$.
3. $Q$ restricts to a bijection from $X'$ onto $Y'$ with a Borel inverse, and $Q(T(x))=S(Q(x))$ for every $x\in X'$.

So $Q$ is an [isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md) from $(X,\mu,T)$ to $(Y,\nu,S)$.

## Depends on

- [Isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [Measurable injections from standard Borel spaces into countably separated spaces are measurable embeddings](../../../../MeasureTheory/measures/measurable-embeddings-of-standard-borel-spaces.md), for the image $Q(X')$ and the inverse map

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
