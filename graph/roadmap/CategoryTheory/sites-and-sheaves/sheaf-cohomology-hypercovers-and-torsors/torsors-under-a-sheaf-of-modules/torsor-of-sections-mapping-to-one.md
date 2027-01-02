# The torsor of sections of an extension mapping to one

Let $(\mathcal{C}, J)$ be a site, $R$ a ring and $M$ a sheaf of $R$-modules, with the hypotheses of
[The class of a torsor](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md).
Let $0 \to M \xrightarrow{\iota} E \xrightarrow{\pi} R \to 0$ be a short exact sequence of sheaves of
$R$-modules, with $R$ the constant sheaf, and let $P_E \subseteq E$ be the subsheaf of sets of the
sections $e$ with $\pi(e) = 1$.

1. With $M$ acting by $e \cdot m = e + \iota(m)$, $P_E$ is an $M$-torsor.
2. The class $[P_E] \in \operatorname{Ext}^1(R, M)$ is the class of the extension $E$.
3. For an $M$-torsor $P$ and the short exact sequence $0 \to M \to E_P \to R \to 0$ attached to it,
   the map sending a section $p$ of $P$ to the image of $[p]$ in $E_P$ is an isomorphism of
   $M$-torsors $P \cong P_{E_P}$.

For each object and each section $e$ of $P_E$ over it, the map $m \mapsto e + \iota(m)$ is a bijection
from the sections of $M$ onto the sections of $P_E$ there, since $\iota$ is the kernel of $\pi$; over
some objects $P_E$ may have no section. Moreover $P_E$ is locally nonempty since $\pi$ is an epimorphism of sheaves. The inclusion
$P_E \subseteq E$ induces a morphism of short exact sequences $E_{P_E} \to E$ that is the identity on
$M$ and on $R$, which gives item 2 by the naturality of extension classes; the map of item 3 is a
morphism of torsors, hence an isomorphism.

## Depends on

- [Sheaf Torsor](sheaf-torsor.md), for $M$-torsors
- [The extension of a torsor](extension-sequence-short-exact.md), for the short exact sequence
  attached to a torsor
- [The class of a torsor](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
  for $[P_E]$

## Proof depends on

- [Morphisms of torsors and trivial torsors](is-iso-and-nonempty-iso-trivial-iff.md),
  for morphisms of torsors being isomorphisms

## Sources

- The Stacks Project, Lemma 21.4.3 (Tag 03AJ), <https://stacks.math.columbia.edu/tag/03AJ>: the
  second paragraph of its proof, which takes, inside a sheaf surjecting onto a quotient, the subsheaf
  of sets of the sections mapping to a given global section, and notes that it is a torsor. Section
  21.4 treats abelian sheaves, the case $R = \mathbb{Z}$.
