# Forgery without queries against Carter–Wegman MACs with a uniform pad

Let $K$ be a finite nonempty set of hash keys, $M$ a set of messages, $T$ a finite abelian group, written additively, and $H : K \times M \to T$ any function. The key of the MAC is a uniform pair $(k, r) \in K \times T$. The tag of a message $m$ is $H(k, m) + r$, and a pair $(m, t)$ is accepted exactly when $t = H(k, m) + r$.

A forger that makes no tagging query draws coins from a discrete distribution of its own, independently of the key, and outputs a pair $(m^*, t^*)$ that is a function of the coins. It succeeds when this pair is accepted. Every such forger succeeds with probability exactly $1/|T|$.

See [Padded keyed hash](padded-keyed-hash.md) for the function that computes the tags, and [One-time security of Carter–Wegman MACs with a uniform pad](carter-wegman-mac-security.md) for forgers that may ask for one tag.

## Proof sketch

Fix the coins, and with them $(m^*, t^*)$. For each hash key $k$ the pair is accepted for exactly one of the $|T|$ pads, $r = t^* - H(k, m^*)$.
