# List PAC learners and list learnability

Let $X$ and $Y$ be measurable spaces, let $H \subseteq Y^X$, and let $k \ge 0$ be an integer. A **$k$-list predictor** (a $k$-menu) is a map $\mu$ assigning to each point $x \in X$ a finite set $\mu(x) \subseteq Y$ of at most $k$ labels; its error on a probability distribution $D$ over $X \times Y$ is $\mathrm{er}_D(\mu) = D\{(x,y) : y \notin \mu(x)\}$. Call $D$ [realizable](../../../sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md) by $H$ if some $h \in H$ has $D\{(x,y) : h(x) \ne y\} = 0$.

The class $H$ is **$k$-list PAC learnable** if for all $\varepsilon, \delta \in (0,1)$ there are an integer $m \ge 0$ and a map from the sequences of $m$ labelled examples to $k$-list predictors such that, for every $D$ realizable by $H$, on $m$ i.i.d. examples from $D$ the output $\mu$ has $\mathrm{er}_D(\mu) > \varepsilon$ with probability at most $\delta$. Measures of sets that are not measurable mean outer measures.

## Remarks

For $k = 1$ and nonempty $Y$ this is PAC learnability of $H$ in the realizable case. This is not part of the formal statement.

The same classes are learnable when one function $m(\varepsilon, \delta)$ and one algorithm that maps samples to $k$-list predictors are asked for, which serve all $\varepsilon, \delta \in (0,1)$. The reason: for $j \ge 1$ take learners for $\varepsilon = \delta = 1/(j+1)$ with strictly increasing sample sizes.

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, "A Characterization of Multiclass Learnability", FOCS (2022), arXiv:2203.01550.
- M. Charikar, C. Pabbaraju, "A Characterization of List Learnability", STOC (2023), arXiv:2211.04956, Definition 2.
