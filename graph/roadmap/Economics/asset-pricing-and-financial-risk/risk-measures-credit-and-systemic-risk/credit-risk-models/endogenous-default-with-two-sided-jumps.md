# Endogenous default with two-sided jumps

Consider the [structural model with double exponential jumps and endogenous default](structural-model-with-double-exponential-jumps-and-endogenous-default.md), with asset value $V$, debt principal $P$, retirement rate $m$, coupon rate $\rho$, tax rate $\kappa$, recovery fraction $\alpha$, firm value $v(V; V_B)$ and equity value $S(V; V_B)$.

Assume $r > 0$ and, except in part 3 of the theorem below, $\lambda, p_u, p_d > 0$. For $\beta \in \{0, m\}$, the equation $G(x) = r + \beta$, with

$$
G(x) = -(r - \delta - \frac{1}{2}\sigma^2 - \lambda\xi) x + \frac{1}{2}\sigma^2 x^2 + \lambda\big( \frac{p_d \eta_d}{\eta_d - x} + \frac{p_u \eta_u}{\eta_u + x} - 1 \big) ,
$$

has exactly four real roots, two of which satisfy $0 < \gamma_{1,\beta} < \eta_d < \gamma_{2,\beta}$. Put

$$
c_{1,\beta} = \frac{\eta_d - \gamma_{1,\beta}}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{2,\beta} + 1}{\eta_d + 1}, \quad
c_{2,\beta} = \frac{\gamma_{2,\beta} - \eta_d}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{1,\beta} + 1}{\eta_d + 1}, \quad
d_{1,\beta} = \frac{\eta_d - \gamma_{1,\beta}}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{2,\beta}}{\eta_d}, \quad
d_{2,\beta} = \frac{\gamma_{2,\beta} - \eta_d}{\gamma_{2,\beta} - \gamma_{1,\beta}} \cdot \frac{\gamma_{1,\beta}}{\eta_d},
$$

and

$$
\epsilon = \frac{\frac{\rho + m}{r + m}(d_{1,m}\gamma_{1,m} + d_{2,m}\gamma_{2,m}) - \frac{\kappa\rho}{r}(d_{1,0}\gamma_{1,0} + d_{2,0}\gamma_{2,0})}{(1 - \alpha)(c_{1,0}\gamma_{1,0} + c_{2,0}\gamma_{2,0}) + \alpha(c_{1,m}\gamma_{1,m} + c_{2,m}\gamma_{2,m}) + 1}.
$$

**Theorem.** Throughout assume $\rho \ge 0$, and that at the default time $\tau$ the recovery $\alpha V_\tau$ is distributed among the outstanding bonds in proportion to their default-free values at that time. In parts 1 and 2 also assume $\frac{\rho + m}{r + m}(d_{1,m}\gamma_{1,m} + d_{2,m}\gamma_{2,m}) > \frac{\kappa\rho}{r}(d_{1,0}\gamma_{1,0} + d_{2,0}\gamma_{2,0})$, so that $\epsilon > 0$.

1. (Endogenous default.) Given the debt level $P$, if $\epsilon P < V$, then the barrier maximizing the equity value $S(V; V_B)$ subject to limited liability ($S(V'; V_B) \ge 0$ for all $V' \ge V_B$) is $V_B^* = \epsilon P$; otherwise it is optimal to default immediately. In the continuation case $\epsilon P < V$ the barrier $V_B^* = \epsilon P$ satisfies the smooth-pasting condition $\partial_V S(V; V_B^*)|_{V = V_B^*} = 0$.
2. (Optimal capital structure.) Let $\alpha < 1$ or $\kappa\rho > 0$. With $V_B^* = \epsilon P$, the firm value $v(V; \epsilon P)$ is a strictly concave function of $P \in (0, V/\epsilon)$, so there is at most one interior optimum. It exists if the right derivative at $0$ is positive and the left derivative at $V/\epsilon$ is negative.
3. (Short-maturity spreads.) Here $\lambda$, $p_u$ or $p_d$ may also be $0$. Take $0 < V_B < V$, and let $\nu(T)$ be the yield to maturity of a unit-principal bond with maturity $T$. Its credit spread $\nu(T) - r$ satisfies

    $$
    \lim_{T \to 0} (\nu(T) - r) = \lambda p_d \Big( \frac{V_B}{V} \Big)^{\eta_d} \Big[ 1 - \frac{\alpha V_B}{P} \cdot \frac{m + r}{m + \rho} \cdot \frac{\eta_d}{\eta_d + 1} \Big],
    $$

    which is strictly positive whenever there is downside jump risk, $\lambda p_d > 0$, under the recovery constraint $\frac{m + r}{m + \rho} \cdot \frac{\alpha V_B}{P} \le 1$.

Part 1 proves the smooth-pasting principle that Leland and Toft had conjectured, and part 3 shows that a structural model with downward jumps has non-zero short-term credit spreads, as reduced-form models do.

## Depends on

- [Structural model with double exponential jumps and endogenous default](structural-model-with-double-exponential-jumps-and-endogenous-default.md): the model, the values and the endogenous default barrier.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchanging the Laplace transform in maturity and the expectation in Lemma 2.1 (Appendix A), where every integrand is non-negative, so no integrability hypothesis is needed.
- [The one-sided Laplace transform](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md): the Laplace transform of the bond price in maturity (Lemma 2.1).
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md): the limit

    $$
    \lim_{T \to 0} E\big[ \frac{1}{T} \int_0^T e^{-r s} \, ds \cdot \mathbf{1}_{\{\tau \ge T\}} \big] = 1
    $$

    in part 3, for integrands bounded by $1$, applied along every sequence $T_k \downarrow 0$, which gives the limit as $T \to 0$ (Appendix C, (C.3)).

- The remaining steps use the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- Assume $\rho\ge0$ in all these steps and $\lambda,p_u,p_d>0$ in all but the last two, and distribute $\alpha V_\tau$ at default as in the theorem. Prove that for $\beta\in\{0,m\}$ the equation $G(x)=r+\beta$ has exactly four real roots, two of which satisfy $0<\gamma_{1,\beta}<\eta_d<\gamma_{2,\beta}$ (used without proof in Chen and Kou, 2009, §2, citing Kou and Wang, 2003, Lemma 2.1).
- Prove that for $0<V_B<V$, the first passage time $\tau=\inf\{t\ge0:V_t\le V_B\}$ and $\beta\in\{0,m\}$, $E[e^{-(r+\beta)\tau}\mathbf 1_{\{\tau<\infty\}}]=d_{1,\beta}(V_B/V)^{\gamma_{1,\beta}}+d_{2,\beta}(V_B/V)^{\gamma_{2,\beta}}$ and $E[e^{-(r+\beta)\tau}V_\tau\mathbf 1_{\{\tau<\infty\}}]=V_B\big(c_{1,\beta}(V_B/V)^{\gamma_{1,\beta}}+c_{2,\beta}(V_B/V)^{\gamma_{2,\beta}}\big)$. On paths on which $V$ never falls to $V_B$, that is $\tau=\infty$, both integrands are zero (used without proof in Chen and Kou, 2009, Appendix A, citing Kou and Wang, 2003).
- Prove that, given that $V$ first falls to $V_B$ by a downward jump, $\ln(V_B/V_\tau)$ is exponential with rate $\eta_d$ and independent of $\tau$ (used without proof in Chen and Kou, 2009, Appendix C, proof of Theorem 3.2).
- Prove that the total debt value $D(V;V_B)=v(V;V_B)-S(V;V_B)$ equals $\frac{P(\rho+m)}{r+m}\big(1-d_{1,m}(V_B/V)^{\gamma_{1,m}}-d_{2,m}(V_B/V)^{\gamma_{2,m}}\big)+\alpha V_B\big(c_{1,m}(V_B/V)^{\gamma_{1,m}}+c_{2,m}(V_B/V)^{\gamma_{2,m}}\big)$ (Chen and Kou, 2009, Lemma 2.1 and Appendix A).
- Prove that $v(V;V_B)=V+\frac{P\kappa\rho}{r}\big(1-d_{1,0}(V_B/V)^{\gamma_{1,0}}-d_{2,0}(V_B/V)^{\gamma_{2,0}}\big)-(1-\alpha)V_B\big(c_{1,0}(V_B/V)^{\gamma_{1,0}}+c_{2,0}(V_B/V)^{\gamma_{2,0}}\big)$ (Chen and Kou, 2009, Lemma 2.1 and Appendix A).
- For the endogenous barrier and capital structure calculations, assume $\rho\ge0$ and $0\le\kappa<1$ with $\frac{\rho+m}{r+m}\sum_{i=1}^2 d_{i,m}\gamma_{i,m}>\frac{\kappa\rho}{r}\sum_{i=1}^2 d_{i,0}\gamma_{i,0}$, so $\epsilon>0$. Prove that a barrier $V_B$ with $S(V';V_B)\ge0$ for all $V'>V_B$ satisfies $V_B\ge\epsilon P$ (Chen and Kou, 2009, Appendix B, fact (i) in the proof of Theorem 3.1).
- Prove that $\partial_V S(V;V_B)|_{V=V_B}=0$ holds exactly when $V_B=\epsilon P$ (Chen and Kou, 2009, Appendix B, fact (ii) in the proof of Theorem 3.1).
- Prove that $\partial_{V_B}S(V;V_B)\le0$ for all $V\ge V_B\ge\epsilon P$ (Chen and Kou, 2009, Lemma B.3 and fact (iv) in the proof of Theorem 3.1).
- Prove that $\partial_V S(V;V_B)>0$ for all $V>V_B\ge\epsilon P$ (Chen and Kou, 2009, Appendix B, fact (iii) in the proof of Theorem 3.1).
- Assume also that $\alpha<1$ or $\kappa\rho>0$. Prove that for $0<P<V/\epsilon$, $v(V;\epsilon P)=V\big(1+\frac{\kappa\rho}{r}\frac PV-B_3(\frac PV)^{\gamma_{1,0}+1}-C_3(\frac PV)^{\gamma_{2,0}+1}\big)$ with $B_3=(1-\alpha)c_{1,0}\epsilon^{\gamma_{1,0}+1}+\frac{\kappa\rho}{r}d_{1,0}\epsilon^{\gamma_{1,0}}>0$ and $C_3=(1-\alpha)c_{2,0}\epsilon^{\gamma_{2,0}+1}+\frac{\kappa\rho}{r}d_{2,0}\epsilon^{\gamma_{2,0}}>0$ (Chen and Kou, 2009, Appendix B, proof of Theorem 3.1). Both power terms are convex costs, so the function is strictly concave and has at most one interior maximizer; for existence assume a positive right derivative at $0$ and a negative left derivative at $V/\epsilon$. If $\kappa\rho=0$, the linear benefit vanishes and there is no interior maximizer.
- For $0<V_B<V$, prove that $P[\tau\le T]=\lambda p_d(V_B/V)^{\eta_d}\,T+o(T)$ as $T\to0$ (used without proof in Chen and Kou, 2009, Appendix C, proof of Theorem 3.2). The gap $\ln(V/V_B)$ is fixed and positive. Reaching $V_B$ without a jump by time $T$ has probability $o(T)$, and two or more jumps have probability $O(T^2)$. Conditional on exactly one jump, the oscillation of the continuous part over $[0,T]$ tends to zero in probability and the jump size has no atom at the gap, so the probability of reaching $V_B$ tends to that of a downward jump at least as large as the gap, $p_d(V_B/V)^{\eta_d}$.
- For $0<V_B<V$, with the payoff $V_\tau\mathbf 1_{\{\tau\le T\}}$ taken as zero when $\tau=\infty$, prove that $E[V_\tau\mathbf 1_{\{\tau\le T\}}]=\frac{\eta_d}{\eta_d+1}V_B\,\lambda p_d(V_B/V)^{\eta_d}\,T+o(T)$ as $T\to0$ (Chen and Kou, 2009, Appendix C, proof of Theorem 3.2). Unlike the four-root calculation, this estimate and the one before it allow $\lambda=0$ or either jump probability to vanish. If $\lambda p_d=0$, jumps cannot help to cross the fixed gap, so $P[\tau\le T]=o(T)$, and since $V_\tau\le V_B$ at passage, $E[V_\tau\mathbf 1_{\{\tau\le T\}}]=o(T)$ as well. If $p_u=0$ and $\lambda>0$, the one-jump argument is unchanged.

## Sources

- N. Chen and S. G. Kou, “Credit spreads, optimal capital structure, and implied volatility with endogenous default and jump risk”, *Mathematical Finance* 19(3) (2009), 343–378, <https://doi.org/10.1111/j.1467-9965.2009.00375.x>; published version hosted by the first author: <https://www1.se.cuhk.edu.hk/~nchenweb/Publications/credit5.pdf>: Section 2 (asset model (2.1), debt issuance (2.2), default payments and constraint (2.4), firm value and equity, the roots of $G$ and Lemma 2.1), Section 3.1 (problems (3.1)–(3.3); Theorem 3.1(a), the endogenous barrier $V_B^* = \epsilon P$ of part 1, with the smooth-pasting paragraph after it; Theorem 3.1(b), the concavity of $v(V; \epsilon P)$ in $P \in (0, V/\epsilon)$ of part 2; proofs in Appendix B) and Section 3.2.1 (Theorem 3.2, the short-maturity spread limit of part 3, with its positivity under (2.4); proof in Appendix C).
