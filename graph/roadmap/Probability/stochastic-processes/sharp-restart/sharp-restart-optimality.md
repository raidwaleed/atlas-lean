# Equality of mean-time infima for sharp and randomized restart

Let the positive, possibly infinite completion time $T$ have positive probability of being finite.
Let $F_R$ be a probability law on $(0,\infty)$. Take i.i.d. trial pairs $(T_n,R_n)$, each with
product law $\mathcal L(T)\otimes F_R$. A trial succeeds when $T\le R$, including ties. Write
$V(F_R)$ for the mean elapsed time, $p(t)=\Pr(T\le t)$ and $b(t)=\mathbb E[\min(T,t)]$. If $\Pr(T\le
R)>0$ and $\mathbb E[\min(T,R)]\lt \infty$, then $V(F_R)=\mathbb E[\min(T,R)]/\Pr(T\le R)$ is finite
and equals $\int b(t)\,dF_R(t)/\int p(t)\,dF_R(t)$. The infimum over these protocols equals the
finite infimum of $b(t)/p(t)$ over fixed $t>0$ with $p(t)>0$. Any period attaining that infimum is
optimal among all admissible renewal protocols.

## Proof sketch

By Wald's identity for the geometric number of trials before completion, $V(F_R)=\mathbb E[\min(T,R)]/\Pr(T\le R)$. Let $M$ be
the infimum of $b(t)/p(t)$ over the $t>0$ with $p(t)>0$. Since $b(t)\ge M\,p(t)$ holds for every $t>0$ (trivially when
$p(t)=0$), integrating against $dF_R(t)$ gives $V(F_R)\ge M$. A fixed period $t$ with $p(t)>0$ is itself such a protocol, with
mean $b(t)/p(t)$, so the two infima are equal.

## Remarks

No random restart protocol, Poisson resetting included, can strictly beat the infimum of the mean completion times that
deterministic periodic (sharp) restart achieves.

## Sources

- A. Pal and S. Reuveni, *First Passage Under Restart*, [pp. 2–3, Eqs. (1)–(4), and Supplemental Material §1, (1.1)–(1.5)](https://arxiv.org/pdf/1607.06048#page=2). The source uses strict success before a deadline and compares with an optimal period when one exists. Here completion wins a tie, the base time can be infinite, and the infima are compared without assuming attainment.
- A. Chechkin and I. M. Sokolov, *Random search with resetting: a unified renewal approach*, Phys. Rev. Lett. 121 (2018), 050601, [APS](https://doi.org/10.1103/PhysRevLett.121.050601).
- M. Luby, A. Sinclair, and D. Zuckerman, *Optimal speedup of Las Vegas algorithms*, Inf. Process. Lett. 47(4) (1993), 173–180, [DOI](https://doi.org/10.1016/0020-0190(93)90029-9).
