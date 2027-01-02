# Fixed points are strongly pairwise stable, and strong pairwise stability implies pairwise stability

In a [finite many-to-many matching market](many-to-many-matching/definitions/market.md) with arbitrary strict preferences,

$$
\mathcal E(P) \subseteq S^*(P) \subseteq S(P),
$$

where $\mathcal E(P)$ is the [fix-point set](fixed-point-operator-of-many-to-many-matching/fixed-point-set.md), and $S^*(P)$ and $S(P)$ are the [stable\* and the pairwise stable matchings](strongly-pairwise-stable-many-to-many-matchings.md). Here a matching $\mu$ is read as the [pre-matching](fixed-point-operator-of-many-to-many-matching/pre-matching.md) that gives each firm $f$ the set $\mu(f)$ and each worker $w$ the set $\mu(w)$.

## Proof sketch

*$\mathcal E(P) \subseteq S^*(P)$.* Let $\mu \in \mathcal E(P)$. It is an [individually rational matching](fixed-points-of-the-many-to-many-operator-are-individually-rational-matchings.md). Suppose $(D, f)$ blocks\* $\mu$, and let $T$ be the [update operator](fixed-point-operator-of-many-to-many-matching/operator.md).

- Every $w \in D$ has $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$, so $D \subseteq U(f, \mu)$, the set of [workers willing to add $f$](fixed-point-operator-of-many-to-many-matching/willing-workers.md). Also $\mu(f) = (T\mu)(f) \subseteq U(f, \mu)$.
- So the choice $\mu(f)$ from $U(f, \mu)$ lies in $\mu(f) \cup D \subseteq U(f, \mu)$, which gives $\mathrm{Ch}(\mu(f) \cup D, P(f)) = \mu(f)$.
- Then $D \subseteq \mu(f)$, which contradicts $D \ne \emptyset$ and $D \cap \mu(f) = \emptyset$.

*$S^*(P) \subseteq S(P)$.* Let $\mu$ be individually rational, and let $(w, f)$ be a pairwise block of $\mu$. Then $D = \{w\}$ satisfies $D \cap \mu(f) = \emptyset$, $D \subseteq \mathrm{Ch}(\mu(f) \cup D, P(f))$ and $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$, so $(D, f)$ blocks\* $\mu$. Hence a stable\* matching has no pairwise block.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.1, the first statement of Theorem 6.1, and Section 11, Lemmas 11.2 and 11.5 with their proofs.
