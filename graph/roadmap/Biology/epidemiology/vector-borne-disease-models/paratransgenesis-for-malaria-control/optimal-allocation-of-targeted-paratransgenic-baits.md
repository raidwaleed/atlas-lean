# Optimal allocation of targeted baits in the Ross–Macdonald model with attractiveness classes

Let $a,b,c,m,\delta,\mu>0$, $0<p<1$ and $x,\gamma,\theta,\tau\ge 0$. Let finitely many classes $i$ of humans have fractions $n_i>0$ with $\sum_in_i=1$ and attractiveness $k_i>0$, where $k_i\ne k_j$ for $i\ne j$. Let $N>0$ be the number of humans, so that there are $Nx$ baits, and let $C_i\ge 0$ be real numbers (the *caps*) with $Nx<\sum_iC_i$.

For $y\ge 0$ let $R_0(y)$ be the [basic reproduction number with attractiveness classes](reproduction-number-with-paratransgenic-baits-and-attractiveness-classes.md) in which $x$ is replaced by $y$. An *allocation* places $B_i$ baits near class $i$: it is a family of real numbers $B_i$ with $0\le B_i\le C_i$ for every class $i$ and $\sum_iB_i=Nx$. A bait near class $i$ inherits the attractiveness $k_i$, so the *effective bait density* is $y(B)=\sum_ik_iB_i/N$, and the reproduction number with the allocation $B$ is $R_0(y(B))$. An allocation is called *greedy* when $B_i=C_i$ for all classes $i,j$ with $k_j<k_i$ and $B_j>0$: a class receives baits only if every more attractive class is filled up to its cap.

1. The function $R_0$ is strictly decreasing on $[0,\infty)$.
2. Exactly one allocation minimizes $R_0(y(B))$ among all allocations.
3. An allocation minimizes $R_0(y(B))$ among all allocations if and only if it is greedy.

## Remarks

The source's claims beyond the statement above. Items 1 to 3 also hold if one $k_i$ is $0$ and there is at least one other class.

If the reproduction number is defined for every allocation and does not depend on the allocation, every allocation minimizes it. If there is only one allocation, it is greedy, and it is the only minimizer if its reproduction number is defined. These two cases are derived here.

## Proof sketch

Put $q=1-p>0$, $\bar k=\sum_in_ik_i$ and $D(y)=p\bar k+qy$. Up to a positive factor that does not depend on $y$,

$$R_0(y)=\frac{e^{-\zeta(y)\tau}}{D(y)\,\big(D(y)(\delta+\theta)+a\gamma qy\big)},\qquad \zeta(y)=\delta+\frac{a\gamma qy}{D(y)}.$$

The denominator is strictly increasing in $y$ and $\zeta$ is nondecreasing, so $R_0$ is strictly decreasing. Minimizing $R_0(y(B))$ is therefore the linear program of maximizing $\sum_ik_iB_i$ over the allocations. They form a nonempty compact set, so a maximum exists. If an allocation is not greedy, moving some baits from a class to a more attractive class that is not full increases the sum, so every maximizing allocation is greedy. Since the $k_i$ are distinct, there is only one greedy allocation: it fills the classes in decreasing order of $k_i$ up to their caps until the $Nx$ baits are used.

## Sources

- Bhushan Kotnis, Joy Kuri, "Evaluating the usefulness of paratransgenesis for malaria control", arXiv (2013). Section 3.3 (targeted bait optimization, Theorem 3). <https://doi.org/10.48550/arXiv.1311.6216>. Published version: Mathematical Biosciences 277 (2016), 117–125, <https://doi.org/10.1016/j.mbs.2016.04.005>; locators above refer to the arXiv version.
