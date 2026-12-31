# Queue-machine steps preserve weak balancing of the encoding

Fix a [queue machine](../queue-machine.md) $M$ and distinct participants for its [encoding](../queue-machine-global-type-encoding.md). Let $(q,w)$ and $(q',w')$ be configurations of $M$ with $(q,w)\to_M(q',w')$. If $\mathsf{G}_q\parallel\widehat w$ is weakly balanced, in the sense of the coinductive [balancing judgment](../balanced-global-type-configurations.md) without its readability side conditions, then $\mathsf{G}_{q'}\parallel\widehat{w'}$ is weakly balanced. This is the weak counterpart of the [preservation of balancing](../queue-steps-preserve-encoded-balance.md).

## Depends on

- [Queue machines](../queue-machine.md)
- [Encoding queue-machine configurations as deconfined global types with queues](../queue-machine-global-type-encoding.md)
- [Balanced type configurations of deconfined global types](../balanced-global-type-configurations.md)

## Proof depends on

None.

## Expansion

A good expansion compares the statement with Lemma 5.5 and the remark after Corollary 5.7 of the source below (not read; unverified).

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3 (2023), <https://doi.org/10.46298/lmcs-19(1:3)2023>, arXiv:2111.11984v6, Lemma 5.5 and the remark after Corollary 5.7 (not read; unverified), for the adaptation to weak balancing. The statement in this form and its proof are derived here.
