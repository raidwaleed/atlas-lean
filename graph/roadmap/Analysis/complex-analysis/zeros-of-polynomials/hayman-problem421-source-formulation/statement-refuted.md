# Statement refuted

Problem 4.21 of Hayman and Lingham, whether there is $A > 0$ such that every sign sequence $a_0, \dots, a_n \in \{\pm 1\}$ has aperiodic autocorrelations $c_k$ with $\sum_{k=1}^{n} c_k^2 > A n^2$, is posed in W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary Edition, Springer, 2019, Problem 4.21.

For $n\ge1$ and signs $a_0,\dots,a_n\in\{1,-1\}$ let $c_k=\sum_{j=k}^na_ja_{j-k}$ and $P(z)=\sum_{j=0}^na_jz^j$. Consider the following four conditions on a real number $A$, where "for all signs" means for all $n\ge1$ and all $a_0,\dots,a_n\in\{1,-1\}$; the second and the third do not depend on $A$.

1. Uniform autocorrelation gap: $\sum_{k=1}^nc_k^2>An^2$ for all signs.
2. Uniform merit factor bound: there is an $M>0$ with $\dfrac{(n+1)^2}{2\sum_{k=1}^nc_k^2}\le M$ for all signs.
3. Boundary energy identity: $|P(e^{i\theta})|^2=n+1+2\sum_{k=1}^nc_k\cos(k\theta)$ for all signs and all real $\theta$.
4. Implication for the fourth moment: if $A$ satisfies condition 1, then $\dfrac1{2\pi}\displaystyle\int_0^{2\pi}|P(e^{i\theta})|^4\,d\theta\ge n^2(1+A)$ for all signs.

Target: no $A>0$ satisfies all four conditions. This negates the conjunction, not condition 1 alone. It follows if condition 1 fails for every $A>0$; taken by itself, it says only that for every $A>0$ at least one of the four conditions fails.

The statement that the target negates is thus that some $A>0$ has the uniform autocorrelation gap,
UniformMeritFactorBound and two ancillary clauses. Source: OpenAI, Asymptotically minimal maxima of real Littlewood polynomials, OpenAI Math Release preprint, 23 September 2026 (unrefereed), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf; OpenAI, Ultraflat real Littlewood polynomials, OpenAI Math Release preprint, 5 October 2026 (unrefereed), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf.

The claim that no such $A$ exists rests only on OpenAI's preprints, whose proofs we have not checked. The linked Lean statement is open: it has no proof here.
