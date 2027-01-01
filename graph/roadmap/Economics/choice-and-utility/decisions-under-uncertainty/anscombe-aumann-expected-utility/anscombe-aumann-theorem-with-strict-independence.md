# Anscombe–Aumann subjective expected utility theorem with strict independence

**Setting.** Let $S$, $\Sigma$, $X$, $\Delta(X)$, the act space $\mathcal{F}$ with its mixtures, $\Delta(\Sigma)$, affine utilities $U\colon \Delta(X) \to \mathbb{R}$ and the axioms weak order, monotonicity, Archimedean continuity and nondegeneracy be as in the [Anscombe–Aumann model](anscombe-aumann-acts-and-ambiguity-model.md). A relation $\succsim$ on $\mathcal{F}$ satisfies *strict independence* if for all $f, g, h \in \mathcal{F}$ and every $\alpha \in (0,1)$, $f \succ g$ implies $\alpha f + (1-\alpha) h \succ \alpha g + (1-\alpha) h$.

**Theorem.**

1. A relation on $\mathcal{F}$ that satisfies weak order and Archimedean continuity satisfies strict independence if and only if it satisfies independence in the form of the [Anscombe–Aumann theorem](anscombe-aumann-subjective-expected-utility.md): for all $f, g, h \in \mathcal{F}$ and every $\alpha \in (0,1]$, $f \succsim g$ if and only if $\alpha f + (1-\alpha) h \succsim \alpha g + (1-\alpha) h$.
2. A relation $\succsim$ on $\mathcal{F}$ satisfies weak order, strict independence, Archimedean continuity, monotonicity and nondegeneracy if and only if there exist a nonconstant affine $U\colon \Delta(X) \to \mathbb{R}$ and a finitely additive probability $P \in \Delta(\Sigma)$ such that for all $f, g \in \mathcal{F}$:

    $$f \succsim g \iff \int U \circ f\,dP \ge \int U \circ g\,dP.$$

    In that case $P$ is unique and $U$ is unique up to a positive affine transformation.

## Depends on

- [Anscombe–Aumann acts and the ambiguity model](anscombe-aumann-acts-and-ambiguity-model.md)
- [Anscombe–Aumann subjective expected utility theorem](anscombe-aumann-subjective-expected-utility.md)

## Proof depends on

- [Anscombe–Aumann subjective expected utility theorem](anscombe-aumann-subjective-expected-utility.md)
- [Herstein–Milnor mixture-space theorem](../../von-neumann-morgenstern-expected-utility-theorem/herstein-milnor-mixture-space-theorem.md)

## Proof sketch

Part 2 follows from part 1 and the Anscombe–Aumann theorem. For part 1, write $f\alpha g$ for $\alpha f + (1-\alpha) g$. Independence gives strict independence, because for a complete relation $f \succ g$ means that $g \succsim f$ fails. Conversely, let $\succsim$ satisfy weak order, Archimedean continuity and strict independence.

- *Mixtures of two acts.* If $f \succ g$ and $1 \ge \alpha > \beta \ge 0$, then $f\alpha g \succ f\beta g$, by strict independence. If $f \sim g$, then $f\alpha g \sim f$: if $k = f\alpha g$ with $0 < \alpha < 1$ were better than both, two uses of strict independence would give $k \succ f\alpha k \succ f\alpha g = k$, and in the same way $k$ is not worse than both.
- *Mixture continuity.* Let $r \succ m = p\alpha_0 q$. Then $r \succ p t m$ for all small $t > 0$: if $p \succ r$, Archimedean continuity gives one such $t$, and the first step gives all smaller ones; if $r \succsim p$, the first step gives it for every $t \in (0,1)$. The same holds with $q$ in place of $p$, and with all preferences reversed. So the sets in the axiom of mixture continuity are closed.
- *Indifference is preserved.* Let $p \sim q$, and suppose that $p\frac12 r \succ q\frac12 r$. By the first step $r$ is not indifferent to $p$. If $r \succ p$, then $r u q \succ q \sim p$ for every $u \in (0,1)$, so $(r u q)\frac12 r \succ p\frac12 r$ by strict independence; that is, $r\gamma q \succ p\frac12 r$ for every $\gamma \in (\frac12, 1)$. But $r \succ p\frac12 r \succ q\frac12 r$, and Archimedean continuity gives a $\gamma \in (\frac12, 1)$ with $p\frac12 r \succ r\gamma q$, a contradiction. If $p \succ r$, then $q \sim p \succ r u p$, so $q\frac12 r \succ p\gamma r$ for every $\gamma \in (0, \frac12)$, while Archimedean continuity for $p\frac12 r \succ q\frac12 r \succ r$ gives a $\gamma \in (0,\frac12)$ with $p\gamma r \succ q\frac12 r$, a contradiction.

So the Herstein–Milnor theorem gives a function $V\colon \mathcal{F} \to \mathbb{R}$ that represents $\succsim$ and satisfies $V(f\alpha g) = \alpha V(f) + (1-\alpha) V(g)$. For $\alpha \in (0,1]$ the inequalities $V(f) \ge V(g)$ and $V(f\alpha h) \ge V(g\alpha h)$ are equivalent, which is independence.

## Expansion

- Compare this form of the independence axiom with the one in Schmeidler's 1989 article, and record where the theorem is stated there with it.

## Sources

- David Schmeidler, *Subjective Probability and Expected Utility without Additivity*, *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053), Section 2, Anscombe–Aumann Theorem, p. 578 (this statement on an arbitrary algebra $\Sigma$ and the simple acts $L_0$, with strict monotonicity, which is equivalent to monotonicity on $L_0$ by the Observation on p. 576); Section 3, Theorem, pp. 578–580, and Remark 3, p. 582 (under the conditions of that Theorem the capacity is additive if and only if independence holds) (not read; unverified).
- F. J. Anscombe and R. J. Aumann, *A Definition of Subjective Probability*, *The Annals of Mathematical Statistics* 34(1):199–205, 1963, [doi:10.1214/aoms/1177704255](https://doi.org/10.1214/aoms/1177704255), Section 4, Theorem, p. 202 (a horse race with finitely many outcomes).
- Itzhak Gilboa and Massimo Marinacci, *Ambiguity and the Bayesian Paradigm*, survey, full version of April 2011 (an abridged version appears in D. Acemoglu, M. Arellano, and E. Dekel (eds.), *Advances in Economics and Econometrics: Tenth World Congress*, Vol. I, Cambridge University Press, 2013), [author's copy](https://itzhakgilboa.weebly.com/uploads/8/3/6/3/8363317/gilboa_marinacci_ambiguity_and_the_bayesian_paradigm_full_version.pdf), Section 3.1 (axioms AA.1–AA.5, with independence AA.3, and Theorem 1: the subjective expected utility representation on the simple acts over an algebra, with $P$ unique and $u$ unique up to a positive affine transformation; footnote 28 in Section 2.2: probabilities are not assumed countably additive).
