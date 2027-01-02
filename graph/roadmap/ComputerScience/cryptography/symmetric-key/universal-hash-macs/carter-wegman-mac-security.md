# One-time security of Carter–Wegman MACs with a uniform pad

Let $K$ be a finite nonempty set of hash keys, $M$ a set of messages with at least two elements, $T$ a finite abelian group, written additively, and $H : K \times M \to T$ a keyed hash. Let $\varepsilon \ge 0$ be such that, for a uniform key $k \in K$,

$$
\Pr_{k}\bigl[H(k, m_1) - H(k, m_0) = \delta\bigr] \le \varepsilon
$$

for all distinct $m_0, m_1 \in M$ and every $\delta \in T$. The key of the MAC is a uniform pair $(k, r) \in K \times T$. The tag of a message $m$ is $H(k, m) + r$, and a pair $(m, t)$ is accepted exactly when $t = H(k, m) + r$.

A forger draws coins from a discrete distribution of its own, independently of the key. It may then ask for the tag of one message, which is a function of the coins, and outputs a pair $(m^*, t^*)$, which is a function of the coins and of the tag that it received, if any. It succeeds when $(m^*, t^*)$ is accepted and it did not ask for the tag of $m^*$. Every forger that makes at most one tagging query succeeds with probability at most $\varepsilon$.

Let $M$ be any nonempty set, and let the other assumptions be as above. A forger that asks for the tag of exactly one message succeeds with probability at most $\varepsilon$, in existential forgery, which is the experiment above, and in strong forgery, where it succeeds when its output $(m^*, t^*)$ is accepted and is not the pair of the message that it asked for and the tag that it received. This is not part of the formal statement.

See [$\varepsilon$-almost-$\Delta$-universal and pairwise-unpredictable hash families](delta-universal-hash-families.md) for the condition on $H$, [Padded keyed hash](padded-keyed-hash.md) for the function that computes the tags, [Forgery without queries against Carter–Wegman MACs with a uniform pad](carter-wegman-mac-without-queries.md) for forgers that ask for no tag, [Strong and existential forgery against deterministic MACs with a uniform key](strong-and-existential-forgery-deterministic-mac.md) for the two notions of forgery, and [Security of Carter–Wegman MACs with independent counter pads](carter-wegman-mac-counter-pads.md) for several tagging queries.

## Proof sketch

Fix the coins. Suppose first that the forger asks for the tag $t$ of a message $m$. As the pad $r$ is uniform, $t$ is uniform and independent of $k$, and given $t$ the output $(m^*, t^*)$ is fixed. If $m^* = m$, the forger fails. If $m^* \ne m$, the pair is accepted exactly when $H(k, m^*) - H(k, m) = t^* - t$, which has probability at most $\varepsilon$ over $k$. Average over $t$. If the forger asks for no tag, its output $(m^*, t^*)$ is fixed; choose a message $m \ne m^*$ and apply the first case to the forger that asks for the tag of $m$ and then outputs $(m^*, t^*)$. Finally average over the coins.

## Sources

- Mark N. Wegman and J. Lawrence Carter, "New Hash Functions and Their Use in Authentication and Set Equality", Journal of Computer and System Sciences, 1981.
- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
