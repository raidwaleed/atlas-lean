# Padded keyed hash

Let $K$ and $M$ be sets, $T$ a set with an addition, and $H : K \times M \to T$ a keyed hash. The *padded hash* of $H$ is the keyed hash $H'$ with keys in $K \times T$ given by

$$
H'\bigl((k, r), m\bigr) = H(k, m) + r .
$$

The second component $r$ of the key is called the *pad*.

See [One-time security of Carter–Wegman MACs with a uniform pad](carter-wegman-mac-security.md) for the MAC that uses $H'$ to compute its tags.

## Sources

- Mark N. Wegman and J. Lawrence Carter, "New Hash Functions and Their Use in Authentication and Set Equality", Journal of Computer and System Sciences, 1981.
- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
