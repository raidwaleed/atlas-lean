# Likelihood-ratio tail tests with and without atoms

Let $f_0,f_1$ be finite nonnegative probability densities on $[0,1]^d$, $d\ge 1$, with respect to Lebesgue measure. Write $P_\pi$ for the law with density $(1-\pi)f_0+\pi f_1$, $0\le\pi\le 1$. The nominal law is $P_0$. Take $r=f_1/f_0$ where $f_0>0$ and $r=+\infty$ where $f_0=0 < f_1$. A common zero needs no decision.

For $X\sim P_0$ put $R=r(X)$. At an observation $x$ where the ratio is defined, consider the inclusive upper tail $p$ and its randomized version $p_U$, with $U$ uniform on $[0,1]$ and independent of the observation:

$$p(x)=P_0(R\ge r(x)),\qquad p_U(x)=P_0(R>r(x))+U P_0(R=r(x)).$$

Both values are zero where the ratio is infinite. Under the null, $p_U$ is uniform on $[0,1]$. For every $0 < \alpha < 1$, rejecting when $p_U\le\alpha$ has size $\alpha$ and maximizes power simultaneously for all $0 < \pi\le 1$ among measurable, possibly randomized tests of size at most $\alpha$.

The inclusive test $p\le\alpha$ has size at most $\alpha$. It has exact size and the same power as the randomized test unless some $s$ satisfies

$$P_0(R>s) < \alpha < P_0(R\ge s).$$

In that case its size is $P_0(R>s)$. In particular $p$ is uniform under the null if and only if $R$ has no atoms. Excluding every relative open ball on which $f_0>0$ and $r$ is constant and nonzero does not suffice for atomlessness.

If $f_1=1$ and $R$ is atomless under $P_0$, the region $\{p\ge\alpha\}$ has nominal mass $1-\alpha$ and minimum Lebesgue volume among measurable regions of nominal mass at least $1-\alpha$.

## Remarks

The source's claims beyond the statement above.

Zhao and Saligrama (2009), §3, Definition 1 and Theorem 1, pp. 4–5 (not read; unverified), claim that the inclusive p-value is uniform under the null and the test is uniformly most powerful under the open-ball condition. Their discussion of uniform mixing concerns density level sets, §3, p. 4 (not read; unverified). The atomless conclusion above uses a different hypothesis.

## Depends on

- [Likelihood-ratio p-value for anomaly detection](anomaly-likelihood-ratio-p-value.md): the inclusive tail and the convention at zero densities, without imposing the open-ball condition.
- [Population p-value test for mixture alternatives](mixture-anomaly-test.md): the mixture family and false-alarm constraint.
- [Minimum volume at a prescribed mass](minimum-volume-set.md): Lebesgue volume at prescribed nominal mass.

## Proof depends on

- [The distributional transform is uniform](../../../../Probability/distributions/distribution-functions/distributional-transform/has-law-distrib-transform.md): randomization on the level sets of $-R$.
- [Neyman–Pearson lemma](../../../../Probability/hypothesis-testing/neyman-pearson-dominated-two-simple.md): the comparison with other tests for each fixed alternative.

## Expansion

Separate calibration at atoms from the common likelihood-ratio ordering and the minimum-volume conclusion for uniform mixing.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and Theorem 1, pp. 4–5 (not read; unverified), for the model and inclusive-tail convention. The calibration, optimality, open-ball distinction and minimum-volume statements are derived here.
