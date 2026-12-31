# Strong and existential forgery against deterministic MACs with a uniform key

Let $K$ be a finite nonempty set of keys, $M$ a set of messages, $T$ a set of tags and $F : K \times M \to T$ a function. The MAC draws a uniform key $k \in K$, tags a message $m$ by $F(k, m)$, and accepts a pair $(m, t)$ exactly when $t = F(k, m)$.

A forger draws coins from a discrete distribution of its own, independently of the key. It then asks for the tags of finitely many messages, possibly none, each a function of the coins and of the earlier answers, and outputs a pair $(m^*, t^*)$, a function of the coins and of all answers. In the *existential* forgery experiment it succeeds when the pair is accepted and $m^*$ is not among the messages that it asked for. In the *strong* forgery experiment it succeeds when the pair is accepted and is not one of the pairs $(m, t)$ of a message that it asked for and the answer that it received. For every forger the two experiments have the same distribution of outcomes, so the two probabilities of success are equal.

See [MAC forgery experiment](../../security-games/generic-security-games/mac-game.md) and [Strong MAC forgery experiment](../../security-games/generic-security-games/mac-strong-game.md) for the two experiments with a general MAC, and [One-time security of Carter–Wegman MACs with a uniform pad](carter-wegman-mac-security.md) for a MAC of this kind.

## Proof sketch

The two conditions agree on every run in which $(m^*, t^*)$ is accepted. If the forger asked for the tag of $m^*$, the answer was $F(k, m^*) = t^*$, so the pair is one of those that it received. If it did not ask for the tag of $m^*$, no pair that it received has $m^*$ as its message.

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
