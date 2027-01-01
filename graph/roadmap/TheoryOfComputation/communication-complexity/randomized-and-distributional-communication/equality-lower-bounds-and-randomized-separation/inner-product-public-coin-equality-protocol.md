# One-bit inner-product public-coin protocol for equality

Let $n \in \mathbb{N}$. The *one-bit inner-product public-coin protocol* $\Pi_{\mathrm{IP}, n}$ for the [equality function](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/eq-fn.md) $\mathrm{EQ}_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ is the [public-coin protocol](../randomized-communication-protocols/public-coin-protocol.md) that takes its public random string $r = (r_1, \dots, r_n)$ uniformly from $R = \{0,1\}^n$ (using $n$ shared random bits). On inputs $(x, y) \in \{0,1\}^n \times \{0,1\}^n$ and shared string $r$:

1. Alice computes the $\mathbb{F}_2$ inner product

    $$
    a_r(x) = \langle x, r \rangle \bmod 2 = \sum_{i=1}^{n} x_i r_i \bmod 2 \in \{0,1\}
    $$

    and sends the single bit $a_r(x)$ to Bob.

2. Bob computes $b_r(y) = \langle y, r \rangle \bmod 2$ and sends the decision bit $\mathbf{1}[a_r(x) = b_r(y)]$, so both parties reach a leaf labelled by that bit, which is the output.

For $n = 0$ the only string $r$ is the empty one and the empty sum is $0$, so $a_r(x) = b_r(y) = 0$: Alice sends $0$, Bob sends $1$, and the protocol outputs $1$.

## Remarks

The source's claims beyond the statement above. Alice sends one bit and Bob sends one bit, so for every $r$ the leaf-labelled protocol tree has depth $2$. The protocol uses $n$ shared random bits. The [random-hash protocol for equality](../randomized-communication-protocols/eq-hash-protocol.md) with parameter $k$, which shares a full random function $\{0,1\}^n \to \{0,1\}^k$, uses $k \cdot 2^n$ of them, that is, $2^n$ for $k = 1$. These remarks are not part of the formal statement.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 3.2, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948). (not read; unverified)
