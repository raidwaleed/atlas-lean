# Otter's asymptotic enumeration theorem for alkanes

The numbers of alkyl radicals and of constitutional alkane isomers with $n$ carbons grow like $b_4\,\beta^nn^{-3/2}$ and $c_4\,\beta^nn^{-5/2}$ with $\beta=2.81546\ldots$, by the square-root-singularity mechanism of Pólya's alkyl equation.

Let $a_n$ and $c_n$ be the numbers of alkyl radicals and of alkane trees with $n$ carbons, with generating function $A(x)=\sum_{n\ge0}a_nx^n$, as in the [Cayley–Pólya functional equation](cayley-polya-alkane-functional-equation.md).

**Theorem.** There is a real number $\beta$ with $2.81546\le\beta<2.81547$ such that $A$ has radius of convergence $1/\beta\in(0,1)$ with a square-root singularity at $1/\beta$: there are $\delta\in(0,1/\beta]$ and real functions $g$ and $h$, analytic at $1/\beta$ with $h(1/\beta)\ne0$, such that

$$A(x)=g(x)-h(x)\sqrt{1-\beta x}\qquad\text{for }\ \frac1\beta-\delta\lt x\lt\frac1\beta .$$

Moreover, there are constants $b_4,c_4>0$ such that, as $n\to\infty$,

$$a_n\sim b_4\,\beta^nn^{-3/2},\qquad c_n\sim c_4\,\beta^nn^{-5/2}.$$

## Remarks

The source's claims beyond the statement above. As for unlabeled trees in general, the unrooted count is smaller than the rooted count by a factor of order $n$: the two asymptotic formulas give $a_n/c_n\sim(b_4/c_4)\,n$. Pólya obtained the exponential growth of the numbers of alkyl radicals and alkanes from his functional equations, and Otter's dissimilarity method gives the $n^{-5/2}$ law for unrooted counts; the same mechanism for all unlabeled trees is [Otter's asymptotic enumeration theorem for unlabeled trees](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/tree-asymptotics/otter-asymptotic-tree-enumeration.md). The numerical constant $\beta$ is computed from the functional equation, not given in closed form.

## Proof sketch

Write $A=1+x\,Z(S_3;A)$ as $F(x,A)=0$ with $F(x,y)=y-1-\tfrac x6\big(y^3+3yA(x^2)+2A(x^3)\big)$, in which $A(x^2)$ and $A(x^3)$ are analytic on a disk of radius $\beta^{-1/2}>\beta^{-1}$; at the point $(1/\beta,A(1/\beta))$ the derivative $F_y$ vanishes, while $F_x$ and $F_{yy}$ do not, which by [the branches of an implicit equation at a quadratic point](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/recursive-schemas/quadratic-implicit-branches.md) gives a square-root singularity at $1/\beta$, and [the transfer theorem](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md) gives $a_n\sim b_4\beta^nn^{-3/2}$. In the dissymmetry formula for $C=\sum_{n\ge1}c_nx^n$ on the [Cayley–Pólya page](cayley-polya-alkane-functional-equation.md), the singular terms of order $(1-\beta x)^{1/2}$ cancel, leaving a $(1-\beta x)^{3/2}$ term, which gives the $n^{-5/2}$ law.

The proof uses [Cayley–Pólya functional equation and dissymmetry theorem for alkyl radicals and alkanes](cayley-polya-alkane-functional-equation.md), [Branches of an implicit equation at a quadratic point](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/recursive-schemas/quadratic-implicit-branches.md) and [Transfer of an expansion at one singularity](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md).

## Sources

- Richard Otter, *The Number of Trees*, Annals of Mathematics 49 (1948), no. 3, 583–599. <https://doi.org/10.2307/1969046>
- G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*, Springer, 1987, chapters *Chemical Compounds*, pp. 58–74, and *Asymptotic Evaluation of the Number of Combinations*, pp. 75–95. <https://doi.org/10.1007/978-1-4612-4664-0>
