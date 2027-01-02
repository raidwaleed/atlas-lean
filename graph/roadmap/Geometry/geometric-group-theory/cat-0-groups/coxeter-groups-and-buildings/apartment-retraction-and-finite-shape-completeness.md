# Apartment retraction and finite-shape completeness

Let $\Delta$ be a building of type $(W,S)$ with $S$ finite, chamber set $\mathcal C$ and Weyl distance $\delta:\mathcal C\times\mathcal C\to W$. There is no restriction on thickness or local finiteness. Write $W_T=\langle T\rangle$ for $T\subseteq S$. In the fundamental chamber $K$ of the Davis complex $\Sigma(W,S)$, let $S(u)=\{s\in S:u\in K_s\}$, where $K_s$ is the mirror of type $s$.

The Davis realization is the quotient

$$
X=|\Delta|_D=(\mathcal C\times K)/{\sim},\qquad
(a,u)\sim(b,v)\iff u=v\ \text{and}\ \delta(a,b)\in W_{S(u)}.
$$

Use the Euclidean pieces of $K$ cut out by the Coxeter cells in the Moussong metric. Write $d$ for the infimum of lengths of finite chains of straight segments in these pieces in the chamber copies. For an apartment $A$, give its realization $|A|_D$ the intrinsic distance $d_A$ obtained using only its chambers.

Fix a chamber $c\in A$. The chamber retraction $\rho_{c,A}$ sends $a$ to the unique chamber of $A$ at Weyl distance $\delta(c,a)$ from $c$. The type-preserving retraction property is that each step across a panel of type $s$ maps to a step of type $s$ or to a single chamber, and the restriction to every apartment containing $c$ is a Weyl-distance-preserving bijection onto $A$.

The claim is that $d$ is a complete length metric, any two points belong to a common apartment, and each $|A|_D$ is a copy of $\Sigma(W,S)$ whose inclusion in $X$ is isometric. The chamber retraction induces a well-defined retraction

$$
R_{c,A}:X\to |A|_D,\qquad [a,u]\mapsto [\rho_{c,A}(a),u].
$$

For every $x,y\in X$ it satisfies

$$
d_A(R_{c,A}x,R_{c,A}y)\le d(x,y),
\qquad d_A(x,R_{c,A}y)=d(x,y)\quad\text{if }x\in [c,K],
$$

where $[c,K]=\{[c,u]:u\in K\}$ includes the mirrors. If $S$ is empty, $X$ is a single point.

## Depends on

- [Tits buildings and apartments](tits-building-and-apartments.md), with the chamber system and Weyl distance
- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md), for $K$, its mirrors and the Moussong metric
- [Metric space](../../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md) and [length space](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/is-length-space.md)
- [Isometry](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md) and [completeness](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Coxeter deletion condition](coxeter-strong-exchange-and-deletion-conditions.md) for the types in a special subgroup
- [The length distance dominates the distance](../../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md)

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Section 18.1, Lemmas 18.1.12 and 18.1.14, Section 18.2, Section 18.3, Lemmas 18.3.3 and 18.3.5, and Appendix I, Proposition I.3.4 (not read; unverified).
