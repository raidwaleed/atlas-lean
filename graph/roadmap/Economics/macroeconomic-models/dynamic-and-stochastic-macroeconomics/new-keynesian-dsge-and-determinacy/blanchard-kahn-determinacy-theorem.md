# Blanchard–Kahn determinacy theorem

The theorem compares the number $m$ of unstable eigenvalues of a linear rational expectations system with the number $n_2$ of its non-predetermined variables, and draws conclusions on the existence and the number of its non-explosive solutions.

Take a [linear rational expectations system](linear-rational-expectations-system.md) with real matrices $A$ and $B$, $n_1$ predetermined and $n_2$ non-predetermined variables, $n = n_1 + n_2 \ge 1$, and shocks $z_t \in \mathbb{R}^k$ as on that page, and suppose that $A$ is nonsingular. Let $C \in \mathbb{C}^{n \times n}$ be an invertible matrix with

$$
C A C^{-1} = \operatorname{diag}(J_1, J_2),
$$

where every eigenvalue of $J_1 \in \mathbb{C}^{(n - m) \times (n - m)}$ satisfies $|\lambda| < 1$ and every eigenvalue of $J_2 \in \mathbb{C}^{m \times m}$ satisfies $|\lambda| > 1$. So $A$ has no eigenvalue on the unit circle, and $m$ counts its eigenvalues outside it with multiplicity. Partition $C$ conformably with $(n_1, n_2)$ columns and $(n - m, m)$ rows into blocks $C_{11}, C_{12}, C_{21}, C_{22}$, and let $\tilde{B}_2 \in \mathbb{C}^{m \times k}$ be the last $m$ rows of $C B$. Two solutions count as equal when they agree almost surely at every time.

**Theorem (Blanchard–Kahn 1980, Proposition 1).**

1. **Determinacy ($m = n_2$):** If $m = n_2$ and the square block $C_{22} \in \mathbb{C}^{n_2 \times n_2}$ is invertible, then for every integrable, $\mathcal{F}_0$-measurable initial state $X_0$ there exists a unique non-explosive solution. Almost surely, at every time $t$, its forward-looking jump coordinates are

    $$
    P_t = -C_{22}^{-1} C_{21} X_t - C_{22}^{-1} \sum_{j=0}^{\infty} J_2^{-(j+1)} \tilde{B}_2 \mathbb{E}_t[z_{t+j}],
    $$

    where the series converges.
2. **Indeterminacy ($m < n_2$):** If $m < n_2$ and $C_{22}$ has full row rank $m$, then for every integrable, $\mathcal{F}_0$-measurable initial state $X_0$ there are infinitely many non-explosive solutions.
3. **No non-explosive solution from a generic state ($m > n_2$):** If $m > n_2$, then the deterministic initial states $X_0 \in \mathbb{R}^{n_1}$ from which a non-explosive solution exists all lie in one proper affine subspace of $\mathbb{R}^{n_1}$. This holds for every shock process $z$ as above; the subspace may depend on $z$.

Blocks of size zero are allowed: $n_1 = 0$, $n_2 = 0$, $k = 0$, $m = 0$ or $m = n$.

## Remarks

The source's claims beyond the statement above. If $m > n_2$, then for generic initial states $X_0$ and shock processes, no non-explosive solution exists. This also holds for random initial states: for each shock process, the integrable, $\mathcal{F}_0$-measurable initial states from which a non-explosive solution exists lie in one proper closed affine subspace of $L^1(\Omega, \mathcal{F}_0; \mathbb{R}^{n_1})$. The last step of the proof sketch gives a condition $a X_0 = h$ almost surely, with a row $a \ne 0$ and $h$ fixed by the shocks.

If $A$ has no eigenvalue on the unit circle, the change of basis to its Jordan normal form, with the eigenvalues of modulus less than $1$ first, is one matrix $C$ as above. This is not part of the formal statement.

## Proof sketch

Transforming variables by $C$ decouples the stable block $J_1$ from the unstable block $J_2$. Because every eigenvalue of $J_2^{-1}$ has modulus strictly less than $1$ and $\mathbb{E}_t[\|z_{t+j}\|]$ is uniformly bounded, iterating the unstable block forward and imposing the non-explosiveness bound determines the $m$ linear combinations $C_{21} X_t + C_{22} P_t$ as convergent discounted sums of expected future shocks. At $t = 0$ these are $m$ restrictions on the $n_2$ free coordinates of $P_0$. If $m = n_2$ and $C_{22}$ is invertible, they determine $P_0$. If $m < n_2$ and $C_{22}$ has rank $m$, they leave free directions. If $m > n_2$, a nontrivial combination of the rows of $C_{22}$ vanishes; the same combination of the rows of $C_{21}$ does not, because the rows of $C$ are linearly independent, so it gives a nontrivial affine condition on $X_0$.

The proof uses [Linear rational expectations difference system](linear-rational-expectations-system.md) and [Exponential stability of linear difference equations](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-difference-equations.md).

## Sources

- Olivier Jean Blanchard and Charles M. Kahn, "The Solution of Linear Difference Models under Rational Expectations", *Econometrica* 48(5):1305–1311, 1980, [doi:10.2307/1912186](https://doi.org/10.2307/1912186), Proposition 1 (pp. 1307–1309).
