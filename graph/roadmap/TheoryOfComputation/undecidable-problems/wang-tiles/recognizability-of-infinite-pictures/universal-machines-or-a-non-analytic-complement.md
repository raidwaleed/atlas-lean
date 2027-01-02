# Turing machines that are universal or have a language with a non-analytic complement

Let $\Sigma=\{a,b\}$, let $(M_z)_{z\in\mathbb N}$ and $L(M_z)\subseteq\Sigma^\omega$ be as on the page on [Turing machines accepting infinite words](turing-machines-on-infinite-words.md), and let $A\subseteq\mathbb N^{\mathbb N}$ be the [analytic set with a non-analytic complement](an-analytic-set-given-by-initial-segments-with-a-non-analytic-complement.md) given by initial segments. Give $\mathbb N^{\mathbb N}$ and $\Sigma^\omega$ the products of the discrete topologies.

There is an injective computable function $\theta\colon\mathbb N\to\mathbb N$ such that for every $z$:

1. $L(M_{\theta(z)})=\Sigma^\omega$ if and only if $L(M_z)=\Sigma^\omega$;
2. if $L(M_z)\ne\Sigma^\omega$, there is a continuous map $\varphi\colon\mathbb N^{\mathbb N}\to\Sigma^\omega$ with $\varphi^{-1}\bigl(L(M_{\theta(z)})\bigr)=A$.

## Depends on

- [Nondeterministic Turing machines accepting infinite words](turing-machines-on-infinite-words.md)
- [An analytic set given by initial segments whose complement is not analytic](an-analytic-set-given-by-initial-segments-with-a-non-analytic-complement.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for computability

## Proof depends on

- [Acceptance of an infinite word by a Turing machine through initial segments](acceptance-of-an-infinite-word-by-initial-segments.md)
- [Turing machines on infinite words that guess a function](turing-machines-guessing-a-function.md), its item 2

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
