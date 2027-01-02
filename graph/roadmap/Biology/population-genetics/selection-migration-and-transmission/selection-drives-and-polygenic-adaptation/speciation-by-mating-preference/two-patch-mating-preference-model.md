# Two-patch mating-preference model

Let $b, \beta, d, c, p$ be real numbers with $c > 0$. A state $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2}) \in \mathbb{R}^4$, in this order, has one coordinate $z_{\alpha,i}$ for each type $\alpha \in \{A, a\}$ and each patch $i \in \{1, 2\}$. Write $\bar\alpha$ for the other type and $\bar i$ for the other patch. The two-patch mating-preference field $F : \mathbb{R}^4 \to \mathbb{R}^4$ has the coordinates

$$
F_{\alpha,i}(z) = z_{\alpha,i}\left[ b\,\frac{\beta z_{\alpha,i} + z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} - d - c\,(z_{\alpha,i} + z_{\bar\alpha,i}) - p\,\frac{z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} \right] + p\,\frac{z_{A,\bar i}\, z_{a,\bar i}}{z_{A,\bar i} + z_{a,\bar i}},
$$

where a quotient with denominator $0$ has the value $0$.

See [Equilibria of the two-patch mating-preference model](equilibria-and-isolation-in-the-two-patch-mating-preference-model.md) for states at which $F$ vanishes, and [Convergence to isolation in the two-patch mating-preference model](convergence-to-isolation-in-the-two-patch-model.md) for solutions of $z' = F(z)$.

## Remarks

The source's claims beyond the statement above. Individuals carry one of two types and live in two patches; the types are ecologically and demographically equivalent and differ only in mating preference. The equation $z' = F(z)$ describes the large-population limit, with $z_{\alpha,i} \ge 0$ the rescaled density of type $\alpha$ in patch $i$. Here $b > 0$ is the birth rate between unlike mates, $\beta \ge 1$ the mating-preference factor (like mates are $\beta$ times more likely to produce viable offspring), $0 \le d < b$ the intrinsic death rate, $c > 0$ the competition intensity and $p > 0$ the migration rate: an individual migrates at a rate proportional to the frequency of the other type in its patch.

For $\beta > 1$, mating preference acts like positive frequency dependence inside each patch: the per-capita birth rate $b(\beta z_{\alpha,i} + z_{\bar\alpha,i})/(z_{\alpha,i} + z_{\bar\alpha,i})$ is larger for the type that is in the majority in the patch. Migration out of a patch vanishes when only one type is present in it.

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 1, Proposition 1.1, Theorem 2, Lemma 3.1, Lemma 3.2, Conjecture 1. Locators use the numbering of the preprint arXiv:1603.01027.
