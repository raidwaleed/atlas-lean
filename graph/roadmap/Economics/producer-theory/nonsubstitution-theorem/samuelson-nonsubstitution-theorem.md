# Samuelson's nonsubstitution theorem

Let $(\mathcal{A}_1, \dots, \mathcal{A}_n)$ be a productive open Leontief technology, as in [Open Leontief production technology](open-leontief-production-technology.md), which also defines techniques, productive matrices and production plans. Then there are a technique, with productive input matrix $\hat A$ and labor vector $\hat \ell$, and a price vector $\hat p \in \mathbb{R}^n$ such that

$$
\hat p = \hat p \hat A + \hat \ell, \qquad \hat p_j \le \hat p \cdot a + \ell \quad \text{for every good } j \text{ and every activity } (a, \ell) \in \mathcal{A}_j,
$$

and such that for every $y \in \mathbb{R}^n_{+}$:

1. there is exactly one $x \in \mathbb{R}^n$ with $x - \hat A x = y$, and $\hat \ell \cdot x = \hat p \cdot y$;
2. $\hat \ell \cdot x$ is the least labor input of a production plan that produces $y$;
3. some production plan that produces $y$ has gross output $x$, labor input $\hat \ell \cdot x$ and, for every good $j$, level $0$ at every activity in $\mathcal{A}_j$ other than the one that the technique selects.

The technique and $\hat p$ are the same for every $y$.

## Remarks

For every $y \in \mathbb{R}^n_{+}$, the minimum labor input over all production plans that produce $y$ equals

$$\hat \ell\, (I - \hat A)^{-1} y,$$

attained by operating only the activities of this technique, at the gross outputs $x = (I - \hat A)^{-1} y$, and the price vector is $\hat p = \hat \ell\, (I - \hat A)^{-1}$ (with the wage normalized to $1$). Indeed $\hat A$ is productive, so $I - \hat A$ is invertible, and $x$ and $\hat p$ solve the linear equations above. This is not part of the formal statement.

In a productive open Leontief economy with a single primary factor and no joint production, one technique minimizes the labor needed for every final demand at once, so the efficient technique and the associated prices do not depend on the composition of demand. Samuelson announced the theorem in 1951, and Arrow's chapter in the same volume proves it in the general case. Extensions to dynamic economies and to economies with durable capital goods are in J. A. Mirrlees, *The Dynamic Nonsubstitution Theorem*, *The Review of Economic Studies* 36(1):67–76, 1969, [doi:10.2307/2296343](https://doi.org/10.2307/2296343), and J. E. Stiglitz, *Non-Substitution Theorems with Durable Capital Goods*, *The Review of Economic Studies* 37(4):543–553, 1970, [doi:10.2307/2296484](https://doi.org/10.2307/2296484). This is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

A proof can go through the following steps.

1. (Productive matrices.) For a productive input matrix $A$, [Productive matrices, spectral radius and the Leontief inverse](productive-matrix-spectral-radius-leontief-inverse.md) gives that $I - A$ is invertible with $(I - A)^{-1} = \sum_{k \ge 0} A^k \ge 0$.
2. (Choice of technique.) Starting from a technique with a productive matrix, repeatedly replace the activity for a good $j$ by an activity $(a, \ell) \in \mathcal{A}_j$ with $\hat p \cdot a + \ell < \hat p_j$, where $\hat p$ is the current price vector. Each replacement keeps the input matrix productive and lowers the price vector in the componentwise order, strictly in coordinate $j$; since there are finitely many techniques, the procedure stops at a technique satisfying the stated price inequalities.
3. (Lower bound.) For any plan producing $y$, the price inequalities give that its labor input is at least $\hat p$ applied to its net output, which is at least $\hat p \cdot y$ because $\hat p \ge 0$.
4. (Attainment.) The gross outputs $x = (I - \hat A)^{-1} y$ satisfy the Leontief balance condition $x = \hat A x + y$, so operating the chosen technique at $x$ produces exactly $y$, with labor input $\hat \ell\, (I - \hat A)^{-1} y = \hat p \cdot y$.

The proof uses [Productive matrices, spectral radius and the Leontief inverse](productive-matrix-spectral-radius-leontief-inverse.md) and [Leontief balance condition for gross output](../../general-equilibrium/leontief-input-output-model/is-gross-output.md).

## Sources

- Kenneth J. Arrow, *Alternative Proof of the Substitution Theorem of Leontief Models in the General Case*, Ch. IX of T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951, pp. 155–164.
- Paul A. Samuelson, *Abstract of a Theorem Concerning Substitutability in Open Leontief Models*, Ch. VII of T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951, pp. 142–146.
- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Appendix A to Chapter 5, Proposition 5.AA.2 (the nonsubstitution theorem, p. 159).
