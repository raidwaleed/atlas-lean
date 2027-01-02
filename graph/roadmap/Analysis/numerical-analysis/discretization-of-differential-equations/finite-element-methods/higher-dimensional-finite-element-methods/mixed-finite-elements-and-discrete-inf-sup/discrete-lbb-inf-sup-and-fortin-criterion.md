# Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion

Let $V$ and $Q$ be real Hilbert spaces, and let $b : V \times Q \to \mathbb{R}$ be a bounded bilinear form with norm $\|b\|$ satisfying the continuous Ladyzhenskaya–Babuška–Brezzi (LBB) inf-sup condition with constant $\beta > 0$:

$$
\sup_{v \in V,\ \|v\|_V \le 1} b(v, q) \ge \beta\,\|q\|_Q \quad \text{for every } q \in Q.
$$

If $V$ and $Q$ are not zero, this says that

$$
\inf_{q \in Q \setminus \{0\}} \sup_{v \in V \setminus \{0\}} \frac{b(v, q)}{\|v\|_V \|q\|_Q} \ge \beta.
$$

Let $V_h \subset V$ and $Q_h \subset Q$ be closed subspaces. The *discrete LBB inf-sup condition* with constant $\beta_h > 0$ is the same condition for $V_h$ and $Q_h$:

$$
\sup_{v_h \in V_h,\ \|v_h\|_V \le 1} b(v_h, q_h) \ge \beta_h\,\|q_h\|_Q \quad \text{for every } q_h \in Q_h,
$$

and if $V_h$ and $Q_h$ are not zero, this says that

$$
\inf_{q_h \in Q_h \setminus \{0\}} \sup_{v_h \in V_h \setminus \{0\}} \frac{b(v_h, q_h)}{\|v_h\|_V \|q_h\|_Q} \ge \beta_h.
$$

A *Fortin operator* is a bounded linear operator $\Pi_h : V \to V_h$ satisfying $b(\Pi_h v, q_h) = b(v, q_h)$ for all $v \in V, q_h \in Q_h$. Then:

1. (**Sufficiency**) if there is a Fortin operator with $\|\Pi_h\|_{\mathcal{L}(V, V_h)} \le C_F$, where $C_F > 0$, then the discrete LBB inf-sup condition holds with the constant $\beta / C_F$;
2. (**Necessity**) conversely, if the discrete LBB inf-sup condition holds with constant $\beta_h > 0$, then there exists a Fortin operator with $\|\Pi_h\|_{\mathcal{L}(V, V_h)} \le \|b\| / \beta_h$.

## Remarks

The source's claims beyond the statement above. A conforming mixed finite-element pair $(V_h, Q_h)$ inherits the continuous inf-sup condition uniformly in $h$ if and only if there exists a uniformly bounded linear Fortin operator preserving the discrete constraint pairing. That is, for a family of pairs $(V_h, Q_h)$, one constant in the discrete condition serves every $h$ if and only if there are Fortin operators $\Pi_h$ whose norms have a common bound.

## Proof sketch

The argument is derived here.

*Sufficiency.* Let $q_h \in Q_h$. For $v \in V$ with $\|v\|_V \le 1$, the vector $\Pi_h v / C_F$ has norm at most $1$, and $b(v, q_h) = b(\Pi_h v, q_h) = C_F\, b(\Pi_h v / C_F, q_h)$. So $\beta \|q_h\|_Q$ is at most $C_F$ times the supremum of $b(\cdot, q_h)$ over the unit ball of $V_h$.

*Necessity.* The closed subspaces $V_h$ and $Q_h$ are Hilbert spaces. Let $v \in V$. By the Babuška–Brezzi theorem for $V_h$, $Q_h$, the inner product of $V$ on $V_h$ and the form $b$, there is exactly one pair $(w, p) \in V_h \times Q_h$ with

$$
\langle w, z \rangle_V + b(z, p) = 0 \quad \text{for all } z \in V_h, \qquad b(w, q_h) = b(v, q_h) \quad \text{for all } q_h \in Q_h.
$$

Put $\Pi_h v = w$. By uniqueness, $\Pi_h$ is linear. The first equation and the discrete condition give $\beta_h \|p\|_Q \le \|w\|_V$. Both equations give $\|w\|_V^2 = -b(w, p) = -b(v, p) \le \|b\|\,\|v\|_V \|p\|_Q$. Hence $\|w\|_V \le (\|b\| / \beta_h) \|v\|_V$.

The proof uses the [Babuška–Brezzi theorem for saddle-point problems](../../banach-ne-as-babu-ka-theorem/babuska-brezzi-theorem-for-saddle-point-problems.md), whose condition on $b$ is of the same kind as the hypothesis of the [Banach–Nečas–Babuška theorem](../../banach-ne-as-babu-ka-theorem/continuous-linear-equiv-of-bilinear-form.md).

## Sources

- [M. Fortin, An analysis of the convergence of mixed finite element methods, *RAIRO Anal. Numér.* 11 (1977), 341–354](https://doi.org/10.1051/m2an/1977110403411), No. 4, Lemma 4.1 and Proposition 4.1, pp. 346–349 (the sufficiency direction; the necessity direction is from Boffi, Brezzi and Fortin below).
- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 5.4.3, Proposition 5.4.3, pp. 296–298.
