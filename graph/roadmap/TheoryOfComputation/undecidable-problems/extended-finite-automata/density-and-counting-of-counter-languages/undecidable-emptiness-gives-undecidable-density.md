# Undecidable emptiness gives undecidable density

For a family of languages effectively closed under right marked concatenation with regular languages, deciding density is at least as hard as deciding emptiness.

**Lemma.** Let $\mathcal L$ be a family of languages, presented by a class of machines, with an undecidable emptiness problem that is effectively closed under right marked concatenation with regular languages, in the sense of [right marked concatenation](right-marked-concatenation.md). Then it is undecidable, given a machine of the class for $L \in \mathcal L$, whether $L$ is dense.

## Proof sketch

Let $L \in \mathcal L$ be given over $\Sigma$, let $\$ \notin \Sigma$ and put $\Sigma' = \Sigma \cup \{\$\}$. By the effective closure, a machine of the class for $L' = L\$(\Sigma')^*$ can be computed from the machine for $L$. By [marked concatenation turns nonemptiness into density](marked-concatenation-turns-nonemptiness-into-density.md), $L'$ is dense over $\Sigma'$ exactly when $L$ is nonempty: if $w \in L$, then every $v \in (\Sigma')^*$ is an infix of $w\$v \in L'$, and if $L$ is empty, then so is $L'$. A decision procedure for density would therefore decide emptiness on $\mathcal L$.

## Depends on

- [Right marked concatenation](right-marked-concatenation.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

- [Marked concatenation turns nonemptiness into density](marked-concatenation-turns-nonemptiness-into-density.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Proposition 7 and its proof (page 7).
