# Majority-vote amplification at any advantage

Let $\Omega$ be a finite set, $G \subseteq \Omega$ with $|G| \ge (1 - \varepsilon)|\Omega|$ for some $0 \le \varepsilon \le 1/2$, and let $r \ge 0$ be an integer. Then among all $2r$-tuples $(\omega_1, \dots, \omega_{2r}) \in \Omega^{2r}$, those with at most $r$ entries in $G$ form at most a

$$
\big(4\varepsilon(1-\varepsilon)\big)^{r}
$$

fraction, the fraction being taken as $0$ when $\Omega$ is empty and $r \ge 1$. Equivalently, for nonempty $\Omega$, $2r$ votes drawn uniformly and independently from $\Omega$, each correct when it falls in $G$, fail to have a strict correct majority with probability at most $(4\varepsilon(1-\varepsilon))^r$; for $\varepsilon = 1/3$ this is $(8/9)^r$.

## Proof sketch

For a fixed set $T$ of at least $r$ wrong positions out of $2r$, the probability that exactly the positions in $T$ are wrong is at most $\varepsilon^{|T|}(1-\varepsilon)^{2r - |T|} \le (\varepsilon(1-\varepsilon))^r$, since $\varepsilon \le 1 - \varepsilon$. There are at most $2^{2r} = 4^r$ such sets, giving $(4\varepsilon(1-\varepsilon))^r$.

## Sources

- E. Kushilevitz and N. Nisan, "Communication Complexity", Cambridge University Press, 1997. (not read; unverified)
- S. Arora and B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
