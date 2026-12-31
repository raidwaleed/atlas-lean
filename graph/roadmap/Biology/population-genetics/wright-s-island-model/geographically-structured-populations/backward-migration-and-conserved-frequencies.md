# Backward migration and conserved frequencies

Let $S$ be a nonempty finite set of demes. In the backward migration matrix $P=(p_{ij})_{i,j\in S}$,
$p_{ij}$ is the fraction of gene copies in deme $i$ after migration that came from deme $j$.
The entries are nonnegative real numbers and each row sums to one. For $p_{ij}>0$, assume that
the copies arriving in $i$ from $j$ carry the allele at its original frequency $x_j$ in $j$.
The migration step alone sends the column $x\in[0,1]^S$ to $Px$, with new frequency
$\sum_{j\in S}p_{ij}x_j$ in deme $i$.

For any real weights $w=(w_i)_{i\in S}$, put $F_w(x)=\sum_{i\in S}w_i x_i$. Then

$$
F_w(Px)=F_w(x)\quad\text{for every }x\in[0,1]^S
\qquad\Longleftrightarrow\qquad w^{\mathsf T}P=w^{\mathsf T}.
$$

For nonnegative weights summing to one, $F_w$ is a weighted allele frequency and the condition
on $w$ is stationarity for the chain that traces a gene copy back to its deme of origin.

## Depends on

- [Stochastic matrix](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Stationary distribution](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- Exchanging the two finite sums and pulling the weight $w_i$ inside, $F_w(Px)=\sum_iw_i\sum_jp_{ij}x_j=\sum_j\bigl(\sum_iw_ip_{ij}\bigr)x_j=F_{w^{\mathsf T}P}(x)$ (plain text; Mathlib, `Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_mul`).
- For each deme $j$, the coordinate vector $e_j$, equal to $1$ at $j$ and $0$ elsewhere, lies in $[0,1]^S$ and satisfies $F_v(e_j)=v_j$ for every real vector $v$ (plain text; Mathlib, `Pi.single`, `dotProduct_single`).
- The stochastic-matrix and stationary-distribution pages under Depends on, for the reading of $w^{\mathsf T}P=w^{\mathsf T}$ as stationarity when $w$ is a probability vector.

## Sources

The conservation criterion is derived here.

For the backward migration matrix:

- T. Nagylaki, The strong-migration limit in geographically structured populations, J. Math. Biol. 9 (1980), 101–114. <https://doi.org/10.1007/BF00275916>
