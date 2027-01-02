# Bell-Chueluecha-Warnke: sunflower bound O(r log l)^l

There is an absolute constant $C$ such that, for all integers $r, \ell \ge 2$, every finite family of at least $(C r \log \ell)^{\ell}$ distinct sets of size $\ell$ contains an $r$-sunflower: $r$ of its sets whose pairwise intersections are all equal. Hence the bound also holds for an infinite family of distinct $\ell$-element sets, which contains a finite family of the required size.

See [Sunflower](../intersecting-families/sunflower-lemma/is-sunflower.md) for sunflowers.

## Proof sketch

Induct on $\ell$ with $\kappa = C r \log \ell$, where $C$ is large enough for the binomial [spread lemma](spread-lemma-random-sets-contain-members-of-spread-families.md) and for $\kappa \ge r$. Take the ground set to be the union of the family.

Suppose first that the family is $\kappa$-spread in the absolute sense, that is, every non-empty set $T$ lies in at most $\kappa^{\ell - |T|}$ members. Independently assign each point uniformly to one of $2r$ labelled classes, allowing empty classes. Each class is a random set that contains each point independently with probability $1/(2r)$, so the spread lemma with failure probability $1/4$ shows that each class contains a member with probability at least $3/4$. By linearity of expectation some assignment has at least $3r/2 \ge r$ classes containing a member, and $r$ such members are pairwise disjoint, an $r$-sunflower with empty kernel.

Otherwise some non-empty set $T$ lies in more than $\kappa^{\ell - |T|}$ members, and $|T| < \ell$ because the members are distinct. Induction applied to the link of $T$ (or, when $|T| = \ell - 1$, picking $r$ of its more than $\kappa \ge r$ singletons) gives an $r$-sunflower in the link. Adding $T$ back to each selected member gives an $r$-sunflower whose kernel contains $T$.

## Remarks

The union bound over only $r$ classes used by Rao needs a failure probability below $1/r$ in each class, for example at most $1/(2r)$, which costs the extra $\log r$. This is not part of the formal statement.

## Sources

- Tolson Bell, Suchakree Chueluecha, Lutz Warnke, "Note on sunflowers", Discrete Mathematics 344(7) (2021); arXiv:2009.09327.
