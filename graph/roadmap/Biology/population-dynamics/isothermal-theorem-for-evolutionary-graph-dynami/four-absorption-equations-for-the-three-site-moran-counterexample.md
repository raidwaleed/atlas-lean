# Four absorption equations for the three-site Moran counterexample

On $V=\{1,2,3\}$ take the irreducible row-stochastic matrix

$$
W=(w_{ij})=\begin{pmatrix}
0 & 1/4 & 3/4 \\
1/4 & 0 & 3/4 \\
1/2 & 1/2 & 0
\end{pmatrix}.
$$

For a real $r > 0$, a mutant has fitness $r$ and a resident has fitness $1$.
At each step choose $i$ with probability proportional to its fitness, then choose $j$
with probability $w_{ij}$ and give $j$ the type of $i$. Let $\varphi(S)$ be the probability
of reaching $V$ from the initial mutant set $S$. The absorption equations give values
$0$ at $\varnothing$ and $1$ at $V$ and equate each other value to its one-step expectation.

The unique solution has four values on the mixed states:

$$
\begin{aligned}
A&=\varphi(\{1\})=\varphi(\{2\}), & B&=\varphi(\{1,2\}),\\
C&=\varphi(\{1,3\})=\varphi(\{2,3\}), & D&=\varphi(\{3\}).
\end{aligned}
$$

They are the unique real solution of

$$
\begin{aligned}
r(B+3C-4A)&=3A, & 3r(1-B)&=2(B-A),\\
3r(1-C)&=(C-D)+3(C-A), & 2r(C-D)&=3D.
\end{aligned}
$$

With $H=4(r+1)(r^2+r+1)$, the values are

$$
\begin{aligned}
A&=\frac{r^2(4r+5)}{H}, & B&=\frac{2r(2r^2+4r+3)}{H},\\
C&=\frac{r(2r+1)(2r+3)}{H}, & D&=\frac{2r^2(2r+1)}{H}.
\end{aligned}
$$

At $r=1$ this gives $(A,B,C,D)=(3/8,3/4,5/8,1/4)$.

## Depends on

- [Stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md), with the three indices labeled $1,2,3$
- [Fitness](fitness.md)
- [Total Fitness](total-fitness.md)
- [Replace](replace.md)
- [Is Fixation Function](is-fixation-function.md)

## Proof depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md)

## Expansion

Separate the exchange of vertices $1$ and $2$ from the solution of the four equations.
For the pair $\{1,3\}$ the two possible losses leave different singleton sets.

## Sources

The four-equation reduction, the values for pairs and the neutral specialization are
derived here. For the matrix and the singleton probabilities:

- A. Galanis, A. Göbel, L. A. Goldberg, J. Lapinskas and D. Richerby, *Amplifiers for the Moran process*, *Journal of the ACM* 64 (2017), Article 5, [arXiv:1512.05632](https://arxiv.org/abs/1512.05632) (2015), Section 8, Proposition 12, Figure 4 and the solution of the absorption equations after the proposition (not read; unverified).
