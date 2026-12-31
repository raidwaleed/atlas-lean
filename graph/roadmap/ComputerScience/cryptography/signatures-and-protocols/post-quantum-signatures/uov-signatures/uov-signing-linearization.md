# UOV signing reduces to solving a linear system

Let $\mathbf{O} \in \mathbb{F}^{v \times o}$ for a field $\mathbb{F}$, and let $\mathcal{P} = (p_1, \dots, p_o)$ be a UOV public map in block form,

$$
p_i(z) = z^{\mathsf T} \begin{pmatrix} P_i^{(1)} & P_i^{(2)} \\ 0 & P_i^{(3)} \end{pmatrix} z \qquad (z \in \mathbb{F}^{v+o}),
$$

where every $p_i$ vanishes on the oil subspace $\mathcal{O}$ spanned by the columns of $\binom{\mathbf{O}}{I_o}$. For any vinegar vector $u \in \mathbb{F}^v$, define $S_i = (P_i^{(1)} + P_i^{(1)\mathsf T})\mathbf{O} + P_i^{(2)}$. Then for every $x \in \mathbb{F}^o$,

$$
p_i\!\left(\binom{u}{0} + \binom{\mathbf{O}}{I_o} x\right) = u^{\mathsf T} P_i^{(1)} u + (u^{\mathsf T} S_i)\, x ,
$$

in every characteristic. Hence $\mathcal{P}(\binom{u}{0} + \binom{\mathbf{O}}{I}x) = y + L x$ is affine in $x$, where $y_i = u^{\mathsf T} P_i^{(1)} u$ and $L$ has the rows $u^{\mathsf T} S_i$, and it equals a target $t$ if and only if $L x = t - y$. So a signing attempt with vinegar values $u$ solves this $o \times o$ linear system: it returns a preimage of $t$ when $L$ is nonsingular, and asks for new vinegar values when $L$ is singular.

## Proof sketch

Expand the quadratic form at a point of the coset of $\mathcal{O}$; the oil–oil part vanishes by the choice of $P^{(3)}$, leaving the constant term and a bilinear cross term that is linear in $x$.

## Sources

- Ward Beullens et al., "UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation", Version 3.0, 2026.
