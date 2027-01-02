# Lie group structure of the two-state general Markov model

The transition matrices of the two-state general Markov model of sequence evolution are the (column) Markov matrices

$$M = \begin{pmatrix} 1-a & b \\ a & 1-b \end{pmatrix}, \qquad \det M = 1 - a - b,$$

stochastic when $0 \le a, b \le 1$ (the binary-symmetric model is $a = b$). The invertible ones form the matrix Lie group $\mathcal G = \{M : a, b \in \mathbb R,\ a + b \neq 1\}$, with identity component $\mathcal G^0$.

**Results.**

(1) $\mathcal G^0 = \{M \in \mathcal G : \det M > 0\}$, and $\mathcal G$ is the disjoint union of $\mathcal G^0$ and one coset $P\mathcal G^0$ ($\mathcal G/\mathcal G^0 \cong \mathbb Z_2$), where $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ swaps the two coordinates; the two are homeomorphic to each other by left multiplication by $P$, and both are connected.

The two components are in fact diffeomorphic. In the parameters $a$ and $b$, left multiplication by $P$ is the affine map $(a, b) \mapsto (1 - a, 1 - b)$. It interchanges the open half-planes $a + b < 1$ (the component $\mathcal G^0$) and $a + b > 1$ (the coset $P\mathcal G^0$) and is its own inverse, so it is smooth with a smooth inverse.

(2) Every element of $\mathcal G^0$ is an exponential of a rate matrix:

$$\mathcal G^0 = \Big\{ e^{Q} : Q = \begin{pmatrix} -\alpha & \beta \\ \alpha & -\beta \end{pmatrix},\ \alpha, \beta \in \mathbb R \Big\}.$$

(3) The Lie algebra of $\mathcal G^0$ is the real span of the elementary rate generators $L_1$ (state $1 \to 2$) and $L_2$ (state $2 \to 1$); this span consists of all real $2 \times 2$ matrices whose columns sum to $0$. It has exactly one nonzero proper ideal, the line spanned by $L_1 - L_2$, which is spanned by the derivative at $s = 0$ of $s \mapsto h_s$ in the one-parameter normal subgroup

$$\mathcal H = \Big\{ h_s = \begin{pmatrix} 1-s & -s \\ s & 1+s \end{pmatrix} : s \in \mathbb R \Big\},$$

where $\mathcal H$ is the kernel of $\det : \mathcal G^0 \to \mathbb R_{>0}$, so $\mathcal G^0/\mathcal H \cong \mathbb R_{>0}$.

(4) Every $M \in \mathcal G^0$ factors uniquely as an $\mathcal H$-perturbation followed by a binary-symmetric evolution:

$$M = e^{Qt}h_s = \frac12\begin{pmatrix} 1+\lambda & 1-\lambda \\ 1-\lambda & 1+\lambda \end{pmatrix}\begin{pmatrix} 1-s & -s \\ s & 1+s \end{pmatrix}, \qquad \lambda = e^{-t} = \det M, \quad s = \frac{a-b}{2\det M}.$$

$M$ is stochastic exactly when $|s| \le \tfrac12(e^t - 1)$.

So, in the two-state case, a Markov matrix with positive determinant is embeddable in a (possibly non-stochastic) continuous-time chain, the determinant measures elapsed time, and the single parameter $s$ measures departure from the binary-symmetric model; the leaves $e^{Qt}\mathcal H$ stratify the model by $\det M$.

## Expansion

Sumner's own steps (arXiv:1212.5311v1, Section 1): the sign of the determinant is a homomorphism $\mathcal G \to \{1,-1\}$ with kernel $\mathcal G^0$, and $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ represents the other coset (p. 3); $\mathcal G$ has trivial centre, and by the theorem he quotes from Stillwell (Theorem 1.1, p. 3) a non-discrete normal subgroup of $\mathcal G^0$ has as tangent space a nonzero ideal of its Lie algebra; from $[L_1, L_2] = L_1 - L_2$ (p. 2) he finds that a one-dimensional ideal is spanned by $L_1 - L_2$ (pp. 3–4); since $(L_1 - L_2)^2 = 0$, $e^{(L_1 - L_2)s} = h_s$, which gives $\mathcal H$ (p. 4); and the factorization takes the binary-symmetric generator $Q = \tfrac12\begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$ in the cosets $e^{Qt}\mathcal H$ (p. 4).

## Sources

- Jeremy G. Sumner, "Lie geometry of 2x2 Markov matrices", arXiv (2012). Section 1 (definitions of $\mathcal G$, Results 1–6, Corollary 1, Theorem 1.1 on normal subgroups and ideals). <https://doi.org/10.48550/arXiv.1212.5311>. Published version: Journal of Theoretical Biology 327 (2013), 88–90, <https://doi.org/10.1016/j.jtbi.2013.01.026>; locators above refer to the arXiv version.
