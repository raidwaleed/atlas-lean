# A Rademacher bound for Lipschitz margin costs of voting classifiers

Let $n$ be a nonnegative integer and let $B \subseteq \mathbb{R}^n$ be nonempty and bounded.
Let $y \in \mathbb{R}^n$ satisfy $|y_i| \le 1$ for every $i$ (labels $\pm 1$ are a special case), and let $\varphi : \mathbb{R} \to \mathbb{R}$ be $L$-Lipschitz for $L \ge 0$. Then, with $R$ the [empirical Rademacher complexity](rademacher-complexity.md),

$$R\big(\{(\varphi(y_i a_i))_i : a \in \operatorname{conv} B\}\big) \le L\, R(B).$$

For $n = 0$, both complexities are zero, with the convention $1/0 = 0$.

For voting, take $B$ to be the set of value vectors of the base classifiers on the sample.
Then $\operatorname{conv} B$ consists of the value vectors of all finite votes $f = \sum_h a_h h$ with $a_h \ge 0$ and $\sum_h a_h = 1$, so the left side is the complexity of their [margin costs](margin-costs.md). The bound combines [convex hull invariance](rademacher-complexity-convex-hull.md) with [the contraction lemma](rademacher-complexity-coord-map-le.md) applied to the coordinate maps $x \mapsto \varphi(y_i x)$, which are $L$-Lipschitz because $|y_i| \le 1$.

## Background

- [The Rademacher risk bound](risk-le-empirical-add-rademacher.md): for the application to a finite class of votes, the loss and margin cost must also satisfy the hypotheses of that bound.
- [AdaBoost's training margins](../../online-learning-and-boosting/adaboost/margin-err-le.md): the empirical side of the margins explanation of boosting.

## Sources

- P. L. Bartlett and S. Mendelson, "Rademacher and Gaussian complexities: risk bounds and structural results", *J. Mach. Learn. Res.* 3 (2002), 463–482, <https://jmlr.csail.mit.edu/papers/volume3/bartlett02a/bartlett02a.pdf>, Theorem 12, parts 2 (convex hulls) and 4 (Lipschitz composition), of which the two ingredients are the analogues in the convention used here; in the signed convention used here, the result bounds the complexity of the margin cost vectors by $L\,R(B)$ on each sample.
- R. E. Schapire, Y. Freund, P. Bartlett and W. S. Lee, "Boosting the margin: a new explanation for the effectiveness of voting methods", *Ann. Statist.* 26 (1998), 1651–1686, Section 2 (the convex hull $\mathcal{C}$ of the base classifiers and the margin $y f(x)$).
