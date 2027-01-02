# Finite observations distinguish full-shift head displacements

Let $d,k\ge 1$ and $n\ge 2$ be integers. Use all tapes $x:\mathbb Z^d\to\Sigma$ with
$\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. Write $C(x,q,h)=(u,q)$,
where $u(i)=x(h+i)$. For a [moving-head machine](recentering-as-a-quotient-of-the-moving-head-monoid.md)
$T$ with finite read and write windows relative to the old head, let
$S_T(x,q)=C(T(x,q,0))$ be its moving-tape action. In both models a machine is a map,
not a choice of local rule.

Choose any rules for two moving-head machines $T,U$, with read windows $R_T,R_U$.
If $S_T(x,q)=S_U(x,q)$ for **every** tape $x$ and state $q$, the rules give the same
head displacement for every state and every pattern on $R_T\cup R_U$, each rule reading
its own restriction of the pattern. The machines agree on all configurations:

$$
T(x,q,h)=U(x,q,h)\qquad(x\in\Sigma^{\mathbb Z^d},\ q\in Q,\ h\in\mathbb Z^d).
$$

Thus $T\mapsto S_T$ is an isomorphism from the monoid of moving-head machines to the
monoid of moving-tape machines, with composition as product. It restricts to an
isomorphism of their groups of reversible machines. In each model these are the units:
maps with a two-sided inverse in the same monoid.

The alphabet restriction is essential. For $n=1$, the distinct head translations
$(x,q,h)\mapsto(x,q,h+a)$, $a\in\mathbb Z^d$, all induce the identity on centered pairs.

## Depends on

- [Recentering as a quotient of the moving-head monoid](recentering-as-a-quotient-of-the-moving-head-monoid.md)
- [Reversible Machines](reversible-turing-machine-group.md)
- [Finite patterns and cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), including multiplicative equivalences

## Proof depends on

- [Sending a unit and its inverse through a homomorphism](../../../semigroups-and-monoids/commutation-ideals-and-units/the-induced-homomorphism-on-unit-groups/sending-a-unit-and-its-inverse-through-a-homomor.md)

## Expansion

Distinguish unequal displacements while keeping both read patterns fixed and both
witness sites outside both write windows. The comparison is on the full shift, not
on a single periodic tape.

## Sources

The separation argument is derived here for the full shift only. For context:

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Corollary 2.18 and Lemma 2.17, p. 13 (not read; unverified).
