# An affine functional that weakly respects another's order is a nonnegative affine transform of it

Let $X$ be a convex subset of a real vector space, and let $u_1, u_2 : X \to \mathbb R$ be affine: $u_k(\lambda x + (1-\lambda) y) = \lambda u_k(x) + (1-\lambda) u_k(y)$ for $x, y \in X$ and $\lambda \in [0,1]$.

**Lemma.** There are $\alpha \ge 0$ and $\beta \in \mathbb R$ with $u_2 = \alpha u_1 + \beta$ if and only if $u_1(x) \ge u_1(y)$ implies $u_2(x) \ge u_2(y)$ for all $x, y \in X$.

No nonemptiness assumption is needed: for $X = \emptyset$ both sides hold (take $\alpha = \beta = 0$). The source states the lemma for a nonempty convex $X$; that statement is the special case of a nonempty $X$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix C.1, Lemma 14 (p. 295). The source cites Ghirardato, Maccheroni and Marinacci (2004), Corollary B.3, for the proof.
