# Reconstruction and uniqueness of the ML-DSA decompositions

Let $q \ge 1$ and $\gamma_2 > 0$ be integers with $2\gamma_2 \mid q - 1$. For every $r \in \mathbb{Z}_q$: $r \equiv r_1 2^d + r_0$ for the outputs $(r_1, r_0)$ of Power2Round at any width $d$, and $r \equiv \mathrm{HighBits}(r)\cdot 2\gamma_2 + \mathrm{LowBits}(r) \pmod q$ with $|\mathrm{LowBits}(r)| \le \gamma_2$. Any integers $a, b$ with $r \equiv a\cdot 2\gamma_2 + b$, $0 \le a < (q-1)/(2\gamma_2)$ and $-\gamma_2 < b \le \gamma_2$ equal Decompose's output: $(\mathrm{HighBits}(r), \mathrm{LowBits}(r)) = (a, b)$. Consequently, if $\|\mathrm{LowBits}(r)\|_\infty < \gamma_2 - \beta$ and $\|s\|_\infty \le \beta$ for an integer $\beta$ and $s \in \mathbb{Z}_q$, where $\|\cdot\|_\infty$ is the absolute value of the representative nearest zero, then $\mathrm{HighBits}(r + s) = \mathrm{HighBits}(r)$.

## Proof sketch

Reconstruction is immediate from the definition (the boundary case shifts by $q - 1 + 1 \equiv 0$). For uniqueness, let $(a, b)$ run over the given range: $a\cdot 2\gamma_2 + b$ then runs once through the $q - 1$ consecutive integers from $-\gamma_2 + 1$ to $q - 1 - \gamma_2$, so two different pairs never agree modulo $q$. The only residue without such a pair is $-\gamma_2$; for every other $r$, Decompose's output is one, hence the only one.

## Sources

- Léo Ducas et al., "CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme", IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018.
- National Institute of Standards and Technology, "Module-Lattice-Based Digital Signature Standard", National Institute of Standards and Technology, 2024.
