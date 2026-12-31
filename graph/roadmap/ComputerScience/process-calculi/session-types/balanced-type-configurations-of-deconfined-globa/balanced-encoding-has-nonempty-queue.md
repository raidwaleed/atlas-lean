# A balanced encoding of a queue-machine configuration has a nonempty queue

Fix a [queue machine](../queue-machine.md) $M=(Q,\Sigma,\Gamma,\triangleleft,s,\delta)$ and distinct participants for its [encoding](../queue-machine-global-type-encoding.md) as deconfined global types $\mathsf{G}_q$ ($q\in Q$) with message queues. For every state $q\in Q$, the type configuration $\mathsf{G}_q\parallel\emptyset$ with the empty message queue is neither [balanced](../balanced-global-type-configurations.md) nor weakly balanced. Equivalently, if the encoding $\mathsf{G}_q\parallel\widehat w$ of a configuration $(q,w)$ is balanced or weakly balanced, then $w$ is not the empty word.

## Depends on

- [Queue machines](../queue-machine.md)
- [Encoding queue-machine configurations as deconfined global types with queues](../queue-machine-global-type-encoding.md)
- [Balanced type configurations of deconfined global types](../balanced-global-type-configurations.md)

## Proof depends on

None.

## Expansion

A good expansion compares the statement with Lemma 5.6 of the source below (not read; unverified).

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3 (2023), <https://doi.org/10.46298/lmcs-19(1:3)2023>, arXiv:2111.11984v6, Lemma 5.6 (not read; unverified), for balanced encodings. The statement in this form, including weak balancing, and its proof are derived here.
