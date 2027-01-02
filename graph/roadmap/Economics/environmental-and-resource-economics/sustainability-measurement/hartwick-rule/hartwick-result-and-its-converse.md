# The Hartwick result and its converse

Consider the setting of [competitive paths and the Hartwick investment rule](competitive-paths-and-the-hartwick-investment-rule.md) with $m$ consumption goods and $n$ capital goods: a time-independent technology $F \subseteq \mathbb R^m \times \mathbb R^n \times \mathbb R^n$ of triples $(c, k, \dot k)$, closed and convex, with $c \ge 0$ and $k \ge 0$ on $F$ and free disposal of investment, and a utility function $u$ that is differentiable on $\mathbb R^m$ and strictly increasing and concave on $c \ge 0$. Let $T > 0$, and let a path $(c(t), k(t))$, $t \ge 0$, be feasible from $k(0)$: for every $t \ge 0$ the derivative $\dot k(t)$ exists, one-sided at $t = 0$, and $(c(t), k(t), \dot k(t)) \in F$. Suppose that the path is competitive during $(0, T)$ at discount factors $\mu$ and prices $(p, q)$, that is, for every $t \in (0, T)$ the derivative $\dot q(t)$ exists, $\mu(t) > 0$, $p(t) \ge 0$, $q(t) \ge 0$,

- $c(t)$ maximizes $\mu(t) u(c) - p(t) c$ over all $c \ge 0$, and
- $(c(t), k(t), \dot k(t))$ maximizes $p(t) c + q(t) \dot k + \dot q(t) k$ over all $(c, k, \dot k) \in F$.

Products of vectors, such as $p(t) c$, are scalar products. Suppose also that $c$ and $\dot k$ are differentiable on $(0, T)$.

**Theorem.**

1. On $(0, T)$, $\mu(t)\, \partial u(c(t))/\partial c_i = p_i(t)$ whenever $c_i(t) > 0$, and $p(t)\dot c(t) + \frac{d}{dt}\big(q(t)\dot k(t)\big) = 0$.
2. *(Hartwick result.)* If the Hartwick investment rule is followed on $(0, T)$, that is, $q(t)\dot k(t) = 0$ for all $t \in (0, T)$, then utility $u(c(t))$ is constant on $(0, T)$.
3. *(Generalized Hartwick result.)* If the generalized Hartwick investment rule is followed on $(0, T)$, that is, $q(t)\dot k(t)$ is constant on $(0, T)$, then utility is constant on $(0, T)$.
4. *(Converse of the generalized result.)* If utility is constant on $(0, T)$, then the value of net investment $q(t)\dot k(t)$ is constant on $(0, T)$, so the generalized Hartwick investment rule is followed.

See [Constant consumption with nonzero net investment in the one-good Ramsey model](constant-consumption-with-nonzero-net-investment-in-the-ramsey-model.md) for the failure of the converse of part 2.

## Remarks

Under the other hypotheses it suffices that $u$ is defined on all nonnegative bundles near each $c(t)$ and has a linear first-order expansion there, and that $c(t)$ maximizes $\mu(t)u(c) - p(t)c$ over the nonnegative bundles in the domain of $u$, as for $u(c) = \log c$ with one good and positive consumption.

The identity $p(t)\dot c(t) + \frac{d}{dt}\big(q(t)\dot k(t)\big) = 0$ does not use the maximization of $\mu(t)u(c) - p(t)c$. In place of the hypotheses on $u$ and on that maximization, it is enough for parts 2 to 4 that, for every $t \in (0, T)$, $c(t)$ maximizes $\mu(t)u(c) - p(t)c$ over a fixed set of bundles on which $u$ is defined and which contains $c(s)$ for every $s \in (0, T)$, and that $u(c(t))$ is differentiable in $t$ on $(0, T)$: then $\mu(t)\frac{d}{dt}u(c(t)) = p(t)\dot c(t)$, since $\mu(t)u(c(t+h)) - p(t)c(t+h)$ is largest at $h = 0$. The first identity of part 1 then holds for each $i$ for which $u$ has a partial derivative in $c_i$ at $c(t)$ and the set contains all bundles that differ from $c(t)$ by a small change of $c_i$ in either direction. This is not part of the formal statement.

Applied on the whole positive time axis, parts 2 and 3 give an egalitarian utility path: if the path is competitive on every $(0, T)$ at the same discount factors and prices, $c$ and $\dot k$ are differentiable on $(0, \infty)$, and $q\dot k$ is constant there, then utility is constant there, since any two times lie in a common interval $(0, T)$.

The source's claims beyond the statement above. Population is constant, each generation lives for an instant, and utility $u(c)$ is strictly increasing, concave and differentiable.

## Proof sketch

(outline; not compared with the source's proof)

The first identity is the first-order condition of the utility condition. Because $F$ does not depend on time, the profit condition at $t$ evaluated at the triple attained at $t + \Delta$ gives a value no larger than at $\Delta = 0$; dividing by $\Delta$ and letting $\Delta \to 0$ from both sides gives $p \dot c + q \ddot k + \dot q \dot k = 0$. Then $\mu \dot u = p \dot c = -\frac{d}{dt}(q \dot k)$, which vanishes when $q\dot k$ is constant, and conversely.

## Sources

- G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts", *Environmental and Resource Economics* 25(2):129–150, 2003, <https://doi.org/10.1023/A:1023909217989>; this page follows the discussion paper (CentER Discussion Paper 2002-52, Tilburg University, 22 May 2002): Lemma 1, Propositions 1–3 with proofs, Incorrect Claim 1 with its Ramsey counterexample, Corollaries 1–2. Its correspondence with the published article has not been assessed.
