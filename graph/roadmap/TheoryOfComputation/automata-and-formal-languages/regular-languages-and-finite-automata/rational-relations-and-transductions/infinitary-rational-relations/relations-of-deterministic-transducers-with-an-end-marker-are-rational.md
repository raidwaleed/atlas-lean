# The relation of a deterministic binary transducer with an end marker is rational

For every [deterministic binary transducer with end marker](deterministic-transducers-with-an-end-marker.md) $\mathcal A$ over $\Sigma_1,\Sigma_2$, the relation $R(\mathcal A)\subseteq\Sigma_1^*\times\Sigma_2^*$ is a [rational relation](../part-01/rational-relations-and-transducers.md). A transducer realizing it is computed from $\mathcal A$; it has the states of $\mathcal A$ together with two bits that record, for each component, whether the end marker has already occurred.

Determinism is not used.

## Depends on

- [Deterministic binary transducer with an end marker](deterministic-transducers-with-an-end-marker.md)
- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)

## Proof depends on

- [Transducers realize exactly the rational transductions](../part-01/transducers-realize-exactly-the-rational-transductions.md)

## Expansion

- Source check: compare with the remark on the rationality of these relations in the source below.

## Sources

- C. Löding and C. Spinrath, "Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words", *Discrete Mathematics & Theoretical Computer Science* 21(3), 2019, Article 4, doi:10.23638/DMTCS-21-3-4, Section 2, as background. The statement in this form and its proof are derived here.
