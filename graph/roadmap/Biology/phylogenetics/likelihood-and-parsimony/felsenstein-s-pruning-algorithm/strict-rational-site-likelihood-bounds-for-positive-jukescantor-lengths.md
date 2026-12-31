# Strict rational site likelihood bounds for positive Jukes–Cantor lengths

Fix a finite rooted tree with exactly three leaves $a,b,c$, one observed
base in $B=\{A,C,G,T\}$ at each leaf and a uniform root distribution.
Write $F(W)$ for the pruning value with edge weights $W$ and root weight
$1/4$ for each base.

Give each edge $e$ a positive rational length $t_e$ and put $x_e=4t_e/3$.
In the unit-rate Jukes–Cantor model the transition matrix $P_e$ has diagonal
entries $(1+3\exp(-x_e))/4$ and off-diagonal entries $(1-\exp(-x_e))/4$.
The site likelihood $L$ is the sum over internal base assignments of $1/4$
times the product of these edge probabilities, with the leaf bases fixed.

For each edge choose an integer $n_e>x_e$. The integers may differ
between edges. The rational numbers

$$
u_e=(1-x_e/n_e)^{n_e},\qquad v_e=(1+x_e/n_e)^{-n_e}
$$

satisfy $0<u_e\le \exp(-x_e)\le v_e<1$. For $i,j\in B$ define the endpoint weights by

$$
[W_e^-(i,j),W_e^+(i,j)]=
\begin{cases}
\left[(1+3u_e)/4,(1+3v_e)/4\right] & i=j,\\
\left[(1-v_e)/4,(1-u_e)/4\right] & i\ne j.
\end{cases}
$$

Use these weights without normalizing the rows. All pruning messages for
$W^-$ and $W^+$ are rational. The two rational pruning values satisfy

$$
0<F(W^-)\le L\le F(W^+).
$$

## Depends on

- [Jukes–Cantor transition probability](../../substitution-models/jukes-cantor-model/jc-prob.md)
- [Site likelihood of a phylogenetic tree](likelihood.md)
- [Pruning is monotone for arbitrary nonnegative transition weights](pruning-is-monotone-for-arbitrary-nonnegative-transition-weights.md): the messages and the weighted sum $F$.

## Proof depends on

- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)

## Sources

The rational pruning bounds are derived here.

- J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*, Journal of Molecular Evolution 17 (1981), 368–376 (pruning convention) (not read; unverified).
- Mathlib v4.36.0, `Real.add_one_le_exp`, `Real.exp_nat_mul` and `Real.exp_neg` (exponential inequalities and identities) (not read; unverified).
