# Recentering as a quotient of the moving-head monoid

Let $d,n,k\ge 1$ be integers, $G=\mathbb Z^d$, $\Sigma=\{0,\ldots,n-1\}$ and
$Q=\{1,\ldots,k\}$. Use the full tape space $X=\Sigma^G$. Write
$(\tau_a x)(i)=x(a+i)$ for $a,i\in G$ and $x\in X$. Centering at the head is the map

$$
C:X\times Q\times G\longrightarrow X\times Q,\qquad C(x,q,h)=(\tau_h x,q).
$$

For finite read and write windows $R,W\subseteq G$, a rule has the form

$$
f:\Sigma^R\times Q\longrightarrow\Sigma^W\times Q\times G.
$$

- A moving-head machine on $(x,q,h)$ reads $p(i)=x(h+i)$ for $i\in R$. If
  $f(p,q)=(w,r,a)$, it writes $w(j)$ at $h+j$ for $j\in W$, leaves all other cells
  unchanged, sets the state to $r$ and moves the head to $h+a$.
- A moving-tape machine on $(u,q)$ reads $p=u|_R$. If $f(p,q)=(w,r,a)$, let $z$ agree
  with $w$ on $W$ and with $u$ elsewhere. The output is $(\tau_a z,r)$: it writes first,
  then takes the letter at $a+i$ as the new letter at $i$.

In each model the machines are the maps realized by such rules, not the tables.
They form monoids under composition. For every moving-head machine $T$ there is a unique
moving-tape machine $S_T$ satisfying

$$
C\circ T=S_T\circ C,\qquad S_T(x,q)=C(T(x,q,0)).
$$

The assignment $T\mapsto S_T$ is a surjective monoid homomorphism: it preserves the
identity, satisfies $S_{T\circ U}=S_T\circ S_U$ for all moving-head machines $T,U$,
and every moving-tape machine occurs. This includes $n=1$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md), for local maps without requiring an inverse
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md), using the translation shift rather than the action by the inverse
- [Associative multiplication with identity and natural powers](../../../semigroups-and-monoids/monoid-structure-and-transport/monoids/associative-multiplication-with-identity-and-nat.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for surjectivity

## Proof depends on

- [Identity is local](../is-local-id.md)
- [Composition of local transformations](../comp.md)

## Expansion

Separate independence of the absolute head position from the existence of a moving-head
lift of each moving-tape rule. Keep both windows relative to the head before it moves.

## Sources

The factorization and surjectivity are derived here. For context on the two models:

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Definition 2.13 and the paragraph after Proposition 2.14, p. 12 (not read; unverified); Corollary 2.6, p. 9 (not read; unverified).
