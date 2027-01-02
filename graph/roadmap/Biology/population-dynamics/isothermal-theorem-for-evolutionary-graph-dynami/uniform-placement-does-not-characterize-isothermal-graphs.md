# Uniform placement does not characterize isothermal graphs

Consider the Moran process on $\{1,2,3\}$ with replacement matrix

$$
W=(w_{ij})=\begin{pmatrix}
0 & 1/4 & 3/4 \\
1/4 & 0 & 3/4 \\
1/2 & 1/2 & 0
\end{pmatrix}.
$$

For each real $r > 0$, choose a vertex $i$ in proportion to its fitness, $r$ for a mutant
and $1$ for a resident. Then vertex $j$ takes the type of $i$ with probability $w_{ij}$.
Write $p_i$ for the probability of eventual fixation starting with just vertex $i$ mutant.

The matrix is irreducible and row-stochastic. The temperatures, or column sums, are
$3/4,3/4,3/2$, so the graph is not isothermal. Yet one mutant placed uniformly at random
has exactly the fixation probability of one mutant in a well-mixed population of three:

$$
\frac{p_1+p_2+p_3}{3}=\frac{r^2}{r^2+r+1}
=\begin{cases}
\dfrac{1-r^{-1}}{1-r^{-3}} & r\ne 1,\\
1/3 & r=1.
\end{cases}
$$

The starting locations do not have equal probabilities. For every $r > 0$,

$$
p_1=p_2,\qquad p_1-p_3=\frac{3r^2}{4(r+1)(r^2+r+1)} > 0.
$$

In particular $p_1=p_2=3/8$ and $p_3=1/4$ at neutrality. Thus even matching the
uniform-placement probability for all positive fitnesses at once does not imply that
the matrix is doubly stochastic.

## Depends on

- [Stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md), with the three indices labeled $1,2,3$
- [Is Fixation Function](is-fixation-function.md)
- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md), including the neutral value
- [Isothermal theorem, "if" direction](average-fixation-eq-moran-fixation.md), for the implication whose converse fails

## Proof depends on

- [Four absorption equations for the three-site Moran counterexample](four-absorption-equations-for-the-three-site-moran-counterexample.md)

## Expansion

Distinguish equality of the uniform average from equality at each vertex. The neutral
case uses the value $1/3$, not the indeterminate quotient obtained by substituting $r=1$.

## Sources

The comparison of the individual probabilities and the neutral case are derived here.
For the matrix, the singleton probabilities, their mean and the failure of the converse:

- A. Galanis, A. Göbel, L. A. Goldberg, J. Lapinskas and D. Richerby, *Amplifiers for the Moran process*, *Journal of the ACM* 64 (2017), Article 5, [arXiv:1512.05632](https://arxiv.org/abs/1512.05632) (2015), Section 8, Proposition 12, Figure 4 and the solution of the absorption equations after the proposition (not read; unverified).
