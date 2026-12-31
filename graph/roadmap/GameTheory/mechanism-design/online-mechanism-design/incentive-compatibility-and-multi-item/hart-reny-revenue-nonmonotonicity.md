# Optimal multi-good revenue is non-monotone

Hart and Reny showed that with two or more goods a seller can be hurt when buyers value the goods more: there are value distributions whose coordinatewise increase strictly lowers the maximal revenue, in sharp contrast with the single-good case.

**Setting.** A seller offers $k$ goods to one buyer with additive values $X=(X_1,\dots,X_k)\in\mathbb{R}^k_+$, a bounded random vector, and utility $X\cdot q-t$ for allocation probabilities $q\in[0,1]^k$ and payment $t$. Let

$$
\mathrm{Rev}(X)=\sup\ \mathbb{E}\bigl[t(X)\bigr]
$$

over all incentive-compatible, individually rational direct mechanisms $(q,t)$, randomized assignments included.

**Theorem (Hart and Reny 2015).** For every $k\ge 2$ there are bounded random value vectors $X$ and $Y$ on a common probability space with $Y_i\ge X_i$ almost surely for every good $i$ (so $Y$ first-order stochastically dominates $X$) but

$$
\mathrm{Rev}(Y)<\mathrm{Rev}(X).
$$

**Remarks.**

- For $k=1$, $\mathrm{Rev}(X)=\sup_p p\Pr(X\ge p)$, which cannot decrease when values increase; the theorem shows this fails as soon as there are two goods.
- The example for $k=2$ is explicit; for $k>2$ add goods valued at zero by both $X$ and $Y$, which leaves both revenues unchanged.
- The source gives conditions that restore monotonicity, among them that the optimal mechanisms are deterministic and symmetric or have submodular prices; they hold with the exact restrictions stated there, including those on the number of goods.

**When revenue cannot fall.** Here is a simple condition of this kind for any number of goods. Consider menus without lotteries that offer bundles $S$ of goods at prices $P(S)$, with $P(\varnothing)=0$, of one of two kinds. Either the price depends only on the number of goods in the bundle, and some numbers may be left out; or all bundles are offered, and $P$ is nondecreasing and submodular. If the menus of one kind come arbitrarily close to $\mathrm{Rev}(X)$, then $\mathrm{Rev}(Y)\ge\mathrm{Rev}(X)$ for every $Y$ with $Y_i\ge X_i$ almost surely for all $i$.

**Proof.** Use the same menu for $Y$, and let an indifferent buyer take a largest best bundle, which is also a most expensive one. For submodular $P$ the buyer's utility is supermodular in $S$, and higher values raise the utility of a larger bundle at least as much as that of a smaller one that it contains. So the largest best bundle grows with the values, and its price does not fall. If only the number counts, a buyer who takes $m$ goods takes the $m$ best ones. For $m<m'$ the total value of the $m'$ best goods minus that of the $m$ best ones does not fall when values rise, so the largest best number does not fall. Its price does not fall either, because a number is never chosen if a larger one costs the same or less.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hart and Reny, Maximal revenue with multiple goods: Nonmonotonicity and other observations, Theoretical Economics 10 (2015), publication record](https://cris.huji.ac.il/en/publications/maximal-revenue-with-multiple-goods-nonmonotonicity-and-other-obs/)
