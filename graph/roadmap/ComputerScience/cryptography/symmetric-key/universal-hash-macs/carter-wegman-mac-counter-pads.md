# Security of Carter–Wegman MACs with independent counter pads

Let $K$ be a finite nonempty set of hash keys, $M$ a set of messages, $T$ a finite abelian group, written additively, and $H : K \times M \to T$ a keyed hash. Let $\varepsilon \ge 0$ be such that $\Pr_k[H(k, m_1) - H(k, m_0) = \delta] \le \varepsilon$ for a uniform key $k \in K$, all distinct $m_0, m_1 \in M$ and every $\delta \in T$. The MAC draws a uniform $k \in K$ and uniform pads $r_0, r_1, r_2, \dots \in T$, all independent. For $i = 0, 1, 2, \dots$ it answers the $i$-th tagging query $m$ with $(i, H(k, m) + r_i)$. It accepts $(m, (i, t))$ exactly when $t = H(k, m) + r_i$.

A forger draws coins from a discrete distribution of its own, independently of the pads and of $k$, makes at most $Q$ tagging queries for a fixed natural number $Q$, each a function of the coins and of the earlier answers, and outputs one pair $(m^*, (i^*, t^*))$ with a natural number $i^*$, a function of the coins and of all answers. It outputs a strong forgery when this pair is accepted and is not one of the pairs of a message that it asked for and the answer that it received. Every such forger outputs a strong forgery with probability at most

$$
\max\bigl(\varepsilon, 1/|T|\bigr) .
$$

If $M$ has at least two elements, then $1/|T| \le \varepsilon$ and this bound is $\varepsilon$. An existential forgery, that is, an accepted pair whose message $m^*$ the forger did not ask for, is a strong forgery, so the same bounds hold for it. If a forger outputs several pairs, these bounds hold for each of the pairs.

See [One-time security of Carter–Wegman MACs with a uniform pad](carter-wegman-mac-security.md) for a single pad and at most one tagging query.

## Proof sketch

Fix the coins. As the pads are uniform and independent, the answers carry no information on $k$, and they fix the output $(m^*, (i^*, t^*))$. If the $i^*$-th query was a message $m$ with answer $(i^*, t)$, there are two cases. For $m^* = m$, the pair is accepted only when $t^* = t$, and then the forger received it. For $m^* \ne m$, it is accepted exactly when $H(k, m^*) - H(k, m) = t^* - t$, which has probability at most $\varepsilon$ over $k$. If there was no $i^*$-th query, then, given $k$ and the answers, $r_{i^*}$ is uniform, so the pair is accepted with probability $1/|T|$.

For two distinct messages $m_0, m_1$ the probabilities $\Pr_k[H(k, m_1) - H(k, m_0) = \delta]$ sum to $1$ over the $|T|$ elements $\delta \in T$, so one of them is at least $1/|T|$.

## Depends on

- [$\varepsilon$-almost-$\Delta$-universal and pairwise-unpredictable hash families](delta-universal-hash-families.md)
- [Strong MAC forgery experiment](../../security-games/generic-security-games/mac-strong-game.md)

## Proof depends on

None.

## Sources

- Mark N. Wegman and J. Lawrence Carter, "New Hash Functions and Their Use in Authentication and Set Equality", Journal of Computer and System Sciences, 1981.
- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
