# The algebraic group model (AGM)

The algebraic group model restricts adversaries in a prime-order group to output each new group element together with an explicit linear representation in terms of all previously received group elements.

Let $\mathbb{G}$ be a cyclic group of prime order $p$, written multiplicatively (bilinear groups are treated below). An algorithm $\mathcal{A}$ interacting with a security game over $\mathbb{G}$ is *algebraic* if, whenever $\mathcal{A}$ outputs a group element $Z \in \mathbb{G}$ after having received group elements $(g_1, \dots, g_m) \in \mathbb{G}^m$ from the game up to that step, $\mathcal{A}$ simultaneously outputs an explicit vector of exponents $(a_1, \dots, a_m) \in \mathbb{F}_p^m$ satisfying

$$
Z = \prod_{i=1}^m g_i^{a_i}.
$$

Inputs of the game that are not group elements must not depend on group elements.

The source extends the AGM to pairing groups only informally, letting the adversary obtain target-group elements by pairing base-group elements (Section 1.3), and its pairing results use a symmetric bilinear map $e: \mathbb{G} \times \mathbb{G} \to \mathbb{G}_T$ (Sections 6 and 7). In a Type-III bilinear group $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e)$ of prime order $p$ (assumed here; not stated in the source), an algebraic adversary outputs separate representations for elements of $\mathbb{G}_1$ over received $\mathbb{G}_1$-elements, for elements of $\mathbb{G}_2$ over received $\mathbb{G}_2$-elements, and for elements of $\mathbb{G}_T$ over received $\mathbb{G}_T$-elements together with all pairings $e(g_{1,i}, g_{2,j})$ of received source-group elements. The AGM is an idealized model intermediate between the standard model and the generic group model: adversaries have direct access to bit-string encodings of group elements, yet security reductions observe their linear representations.

## Depends on

- [Bilinear groups](../../../../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)
- [Discrete-logarithm advantage](../../../../../public-key/hardness-assumptions/dlog-advantage.md)

## Proof depends on

- [Bilinear groups](../../../../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)
- [Discrete-logarithm advantage](../../../../../public-key/hardness-assumptions/dlog-advantage.md)

## Sources

- G. Fuchsbauer, E. Kiltz, and J. Loss, "The Algebraic Group Model and its Applications", *CRYPTO 2018*, LNCS 10992, Section 2.1, Definition 1 (algebraic algorithms), Section 1.3 and Sections 6–7 (pairing groups) ([DOI 10.1007/978-3-319-96881-0_2](https://doi.org/10.1007/978-3-319-96881-0_2)).
