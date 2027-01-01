# Rao's sunflower bound

There is an absolute real constant $C$ with the following property. Let $r$ and $\ell$ be natural numbers, zero allowed, and let $\mathcal F$ be a finite family of distinct sets, each with exactly $\ell$ elements. If

$$|\mathcal F| > \big(C\, r \log(\ell r)\big)^{\ell},$$

then $\mathcal F$ contains an $r$-sunflower: a subfamily $S\subseteq\mathcal F$ with exactly $r$ members, together with a finite set $Y$, such that $A\cap B=Y$ for any two distinct members $A,B$ of $S$. Here $\log$ is the natural logarithm, with $\log 0=0$, and $0^0=1$.

See [Alweiss–Lovett–Wu–Zhang sunflower bound](../intersecting-families/sunflower-lemma/theorem-1-4.md), [Bell-Chueluecha-Warnke: sunflower bound O(r log l)^l](bell-chueluecha-warnke-sunflower-bound.md) and [A sunflower bound of order `(r log w) ^ w`](../intersecting-families/sunflower-lemma/exists-is-delta-system-of-log-pow-lt-car.md).

## Remarks

This simplifies and, for all sufficiently large $\ell$ and every $r \ge 1$, slightly sharpens the Alweiss–Lovett–Wu–Zhang bound in the form $(\log \ell)^{\ell}(r\log\log \ell)^{O(\ell)}$, with a constant larger than $1$ in $O(\ell)$.

## Proof sketch

Take $C \ge \max(2,B)$, where $B$ is the constant of the binomial form of the [spread lemma](spread-lemma-random-sets-contain-members-of-spread-families.md). If $\ell = 0$, there is only one set of size $\ell$, so the hypothesis fails; if $r = 0$, take $S = \emptyset$; if $r = 1$ and $\ell \ge 1$, the family is nonempty and any one of its members will do. Let $\ell \ge 1$ and $r \ge 2$, and put $\kappa = C r\log(\ell r)$, so that $\kappa \ge r$ and $|\mathcal F| > \kappa^{\ell}$. Take a set $T$ of maximum size with $|\mathcal{F}_T| > \kappa^{\ell-|T|}$, where $\mathcal{F}_T = \{F \setminus T : F \in \mathcal{F}, F \supseteq T\}$ ($T = \emptyset$ qualifies). Then $|T| < \ell$, since $|\mathcal{F}_T| \le 1$ when $|T| = \ell$ and $\mathcal{F}_T$ is empty when $|T| > \ell$, and by maximality every nonempty $Z$ disjoint from $T$ lies in at most $\kappa^{\ell-|T|-|Z|}$ members of $\mathcal{F}_T$: the link is a family of $k = \ell - |T|$ element sets, $\kappa$-spread in the absolute sense, with more than $\kappa^{k}$ members. If $k = 1$, the link has more than $\kappa \ge r$ singletons $\{x_i\}$, and $r$ of the sets $T \cup \{x_i\}$ form an $r$-sunflower. If $k \ge 2$, the binomial form of the spread lemma with $\delta = \varepsilon = 1/r$ (which needs $\kappa \ge B r \log(kr)$, true because $C \ge B$ and $k \le \ell$) shows that a random subset of density $1/r$ of the union of the members of $\mathcal F$ contains a member of the link with probability greater than $1 - 1/r$. The subfamily $\{F \in \mathcal{F} : F \supseteq T\}$ has at least two members, so its kernel $K \supseteq T$ is not one of them, and $F \setminus K \subseteq F \setminus T$; hence it is a $(1/r, 1/r)$-robust sunflower and contains an $r$-sunflower of $\mathcal{F}$ (see [Robust sunflowers contain sunflowers](robust-sunflowers-contain-sunflowers.md)).

## Sources

- Anup Rao, "Coding for sunflowers", Discrete Analysis 2020:2 (2020); arXiv:1909.04774 (Lemmas 2 and 4 and the reduction to spread sequences in Section 1).
