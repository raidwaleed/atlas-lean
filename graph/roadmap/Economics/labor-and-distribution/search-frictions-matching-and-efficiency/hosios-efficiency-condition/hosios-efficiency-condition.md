# Hosios efficiency condition for search and matching markets

In the [random search and matching model](random-search-matching-model.md), let $\beta$ be the worker's bargaining share, $y$ the output of a filled job, $z$ the flow value of unemployment, $c$ the flow cost of a vacancy, $r$ the discount rate and $\delta$ the separation rate, with $0\lt\beta\lt 1$, $z\lt y$ and $c,r,\delta\gt 0$.

A *matching function* is a map $M:\mathbb R^2\to\mathbb R$ that on $(0,\infty)^2$ is continuously differentiable, concave, homogeneous of degree one and strictly increasing in each argument, with $M_u,M_v\gt 0$ there. For $\theta\gt 0$ put

$$q(\theta)=M(1/\theta,1),\qquad \eta(\theta)=-\frac{\theta q'(\theta)}{q(\theta)}.$$

An *equilibrium tightness* of $M$ is a $\theta\gt 0$ satisfying the job-creation condition

$$(1-\beta)(y-z)=\frac{c}{q(\theta)}\big(r+\delta+\beta\theta q(\theta)\big),$$

and a *planner steady-state tightness* of $M$ is a $\theta\gt 0$ satisfying the planner's steady-state optimality condition

$$(1-\eta(\theta))(y-z)=\frac{c}{q(\theta)}\big(r+\delta+\eta(\theta)\theta q(\theta)\big).$$

**Theorem.**

1. Let $M$ be a matching function and $\theta^*$ an equilibrium tightness of $M$. Then $\theta^*$ is a planner steady-state tightness of $M$ if and only if $\beta=\eta(\theta^*)$.
2. Let $M(u,v)=Au^{\eta}v^{1-\eta}$ with $A\gt 0$ and $0\lt\eta\lt 1$ (Cobb–Douglas). Then $M$ has exactly one equilibrium tightness $\theta_1$ and exactly one planner steady-state tightness $\theta_2$, and $\theta_1=\theta_2$ if and only if $\beta=\eta$.

## Remarks

Search equilibrium satisfies the planner's steady-state optimality condition exactly when the worker's bargaining share equals the matching elasticity with respect to unemployment. This is part 1 in words.

This is the continuous-time version with a positive discount rate $r$. Hosios (1990) derives the sharing rule in a discrete-time model with a zero discount rate, by comparing steady states; Acemoglu's lecture notes and the survey of Rogerson, Shimer and Wright give the condition with discounting. The entries under "Sources" name the places. This is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

The planner’s current-value Hamiltonian is $H=y(1-u)+zu-c\theta u+\mu[\delta(1-u)-\theta q(\theta)u]$. Since $(\theta q(\theta))^{\prime}=(1-\eta(\theta))q(\theta)$ and steady-state unemployment is positive, $H_\theta=0$ gives $\mu=-c/[(1-\eta(\theta))q(\theta)]$. The stationary costate equation $r\mu=H_u$ gives $\mu(r+\delta+\theta q(\theta))=-(y-z)-c\theta$. Substitution yields the planner condition above.

*Part 1.* Suppose $\theta^*$ satisfies the job-creation condition. Subtracting it from the planner condition at $\theta^*$ shows that $\theta^*$ satisfies the planner condition if and only if

$$\big(\beta-\eta(\theta^*)\big)(y-z)=\big(\eta(\theta^*)-\beta\big)c\theta^*,\quad\text{that is}\quad\big(\beta-\eta(\theta^*)\big)(y-z+c\theta^*)=0.$$

Since $y-z+c\theta^*\gt 0$, this holds exactly when $\beta=\eta(\theta^*)$.

*Part 2.* Here $q(\theta)=A\theta^{-\eta}$ and $\eta(\theta)=\eta$ for every $\theta\gt 0$, and $M$ is a matching function. With $b=\beta$ for the job-creation condition and $b=\eta$ for the planner condition, each condition reads

$$(1-b)(y-z)=\frac{c(r+\delta)}{A}\theta^{\eta}+bc\theta.$$

The left side is positive, and the right side is continuous and strictly increasing in $\theta$, from $0$ to $\infty$ on $(0,\infty)$, so there is exactly one solution. If $\beta=\eta$, the two conditions are the same, so $\theta_1=\theta_2$. If $\theta_1=\theta_2$, part 1 gives $\beta=\eta$.

## Sources

- Arthur J. Hosios, *On the Efficiency of Matching and Related Models of Search and Unemployment*, *The Review of Economic Studies* 57(2):279–298, 1990, [doi:10.2307/2297382](https://doi.org/10.2307/2297382), Section 2 (p. 281: the common discount rate is set to zero so that steady states can be compared directly) and Section 3 (pp. 284–286: the efficiency conditions (12)–(13) and the sharing rule (14), under which the worker's share equals the elasticity of the matching technology with respect to unemployment), for the zero-discount condition.
- Daron Acemoglu, *Labor Economics, 14.661. Lectures 11-13: Search, Matching and Unemployment*, lecture slides, MIT, December 5, 7 and 12, 2017, MIT OpenCourseWare 14.661 Fall 2017, [ocw.mit.edu](https://ocw.mit.edu/courses/14-661-labor-economics-i-fall-2017/e1fd925bb0b2ab9452147baee5c1b0b5_MIT14_661F17_lec11_13.pdf), slides 64–67 (the planner's problem without discounting and the Hosios condition $\beta=\eta(\theta)$ as the condition for efficiency) and slides 68–70 (efficiency with discounting: the planner maximizes the discounted surplus subject to the law of motion of employment, its solution $\frac{r+s+\eta(\theta)q(\theta)\theta}{q(\theta)[1-\eta(\theta)]}\gamma_0=y-z$ is compared with the equilibrium condition, and $\eta(\theta)=\beta$ decentralizes the constrained efficient allocation), with job-destruction rate $s$ and vacancy cost $\gamma_0$ in place of $\delta$ and $c$ here.
- Richard Rogerson, Robert Shimer, and Randall Wright, *Search-Theoretic Models of the Labor Market: A Survey*, NBER Working Paper 10655, August 2004, [doi:10.3386/w10655](https://doi.org/10.3386/w10655), Section 4.3, equation (39) (the bargaining equilibrium of the continuous-time model with discount rate $r$), and Section 8.2, equations (104)–(107) (the planner's problem for this model with discounting, its first-order and envelope conditions, and the conclusion that the bargaining equilibrium coincides with the planner's solution if and only if the Hosios condition holds).
- Economic Sciences Prize Committee of the Royal Swedish Academy of Sciences, *Markets with Search Frictions*, Scientific Background on the Sveriges Riksbank Prize in Economic Sciences in Memory of Alfred Nobel 2010, [nobelprize.org](https://www.nobelprize.org/uploads/2018/06/advanced-economicsciences2010.pdf), Section 2.2 and its footnote 1 (the Hosios condition, stated for a Cobb–Douglas matching function with constant elasticity) and Section 3.1 (the continuous-time benchmark model with discount rate $r$: the Beveridge curve (5), the free-entry condition (10), and the wage equation (13)).
