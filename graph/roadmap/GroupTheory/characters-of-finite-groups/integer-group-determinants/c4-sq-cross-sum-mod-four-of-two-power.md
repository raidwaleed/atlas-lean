# Two conditions forcing $b_0 b_2 + b_1 b_3 + c_0 c_2 + c_1 c_3 \equiv 2 \pmod 4$

Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$, alternating sums
$c_i$ and Gaussian integers $\beta$, $\gamma$; let $D_4$ be the $4 \times 4$ circulant
determinant, and put $D = D_4(b) D_4(c)$, $N = \beta \bar\beta \gamma \bar\gamma$ and
$Q = b_0 b_2 + b_1 b_3 + c_0 c_2 + c_1 c_3$. If every $b_i$ is odd and $D = 2^{11} (2t + 1)$
for some integer $t$, then $Q \equiv 2 \pmod 4$. If $D = 2^{11} (2t + 1)$ and
$N = 2^4 (2s + 1)$ for some integers $t$ and $s$, then $Q \equiv 2 \pmod 4$.

The source's Lemma 17 states the second part only when $b_0 \equiv b_2$, $b_1 \equiv b_3$ and
$b_0 \not\equiv b_1 \pmod 2$; it is the special case of this statement. The parity condition
is not needed: if the pair sums $b_0 + b_2$ and $b_1 + b_3$ have different parity, Lemma 10
makes $D$ odd; if both are odd, Lemma 16 excludes $2^4 \parallel N$; if every $b_i$ is even,
Lemma 15 excludes $2^{11} \parallel D$; and if every $b_i$ is odd, the first part applies.

## Sources

- Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 17.
