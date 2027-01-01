# Ranking-matching lemma: some candidate has a perfectly matchable domination graph

Let $V$ be a finite set of voters and $C$ a finite nonempty set of candidates, and let $\sigma$ be a ranking profile: every voter $v$ has a strict total ranking $\succ_v$ of $C$. Write $a\succeq_v c$ for $a=c$ or $a\succ_v c$, and let $\mathrm{top}(v)$ be the candidate that $v$ ranks first.

There is a candidate $a$ whose [domination graph](domination-graph-of-a-candidate.md) $G_\sigma(a)$ has a perfect matching. More generally, for any weights $p : V \to \mathbb{R}_{\ge 0}$ and $q : C \to \mathbb{R}_{\ge 0}$ with $\sum_v p(v) = \sum_c q(c)$, there is a candidate $a$ admitting a fractional perfect matching between voters (weights $p$) and candidates (weights $q$) in which voter $v$ is matched only to candidates $c$ with $a \succeq_v c$: there are numbers $w(v,c)\ge0$, with $w(v,c)=0$ unless $a\succeq_v c$, such that $\sum_c w(v,c)=p(v)$ for every $v$ and $\sum_v w(v,c)=q(c)$ for every $c$.

## Proof sketch

(outline; not compared with the source's proof)

By a weighted version of Hall's theorem, a fractional perfect matching exists exactly when every set of voters has total weight at most the weight of the candidates it may be matched to. Suppose the lemma fails and take a counterexample election with the smallest number of voters. For each candidate $a$ fix a minimal set of voters violating Hall's condition for $a$, and study how these violating sets for different candidates intersect. Removing a suitable violating set of voters together with the candidates they dominate, and renormalizing the weights, gives a smaller election; by minimality it has a candidate with a fractional perfect matching, and combining that matching with the removed part contradicts the choice of the counterexample. A suitable candidate can be found in strongly polynomial time by testing each candidate.

## Remarks

For every ranking profile $\sigma$ there exists a candidate $a$ whose domination graph $G_\sigma(a)$ has a perfect matching. More generally, for any weights $p : V \to \mathbb{R}_{\ge 0}$ and $q : C \to \mathbb{R}_{\ge 0}$ with $\sum_v p(v) = \sum_c q(c)$, there is a candidate $a$ admitting a fractional perfect matching between voters (weights $p$) and candidates (weights $q$) in which voter $v$ is matched only to candidates $c$ with $a \succeq_v c$; the case $q(c) = \lvert \{ v' : \mathrm{top}(v') = c \}\rvert$ gives the domination statement.

These two claims hold for any set $V$ of voters, as the page of the [domination graph](domination-graph-of-a-candidate.md) allows, with $C$ finite and nonempty; the weights $q(c)=\lvert\{v':\mathrm{top}(v')=c\}\rvert$ of the last sentence are real numbers only for finite $V$. For the weighted statement, combine the voters with the same ranking and add their weights. There are finitely many rankings and the common total is finite, so the finite result applies to the rankings; divide the weight assigned to each ranking of positive weight among its voters in proportion to their weights. For the perfect matching with infinite $V$, some candidate $a$ is the first choice of a set $B$ of $\lvert V\rvert$ voters, since $C$ is finite. In $G_\sigma(a)$ every left voter is joined to every right voter in $B$, whose first choice is $a$, and every left voter in $B$ is joined to every right voter, since it ranks $a$ first. Split the right copy of $B$ into two sets of cardinality $\lvert V\rvert$, match the left voters outside $B$ injectively into the first, and match the left copy of $B$ bijectively with the remaining right voters, of which there are $\lvert V\rvert$.

For finite $V$: for a fixed $a$, put $N_a(S)=\{c\in C: a\succeq_v c\text{ for some }v\in S\}$. The required fractional matching exists exactly when $\sum_{v\in S}p(v)\le\sum_{c\in N_a(S)}q(c)$ for every $S\subseteq V$. Indeed, join a source to the voters with capacities $p(v)$, each voter to its allowed candidates with capacity equal to the total weight, and the candidates to a sink with capacities $q(c)$. By max-flow/min-cut these inequalities are precisely the condition for sending the total weight. Testing each candidate with a strongly polynomial maximum-flow algorithm therefore also finds a suitable candidate in strongly polynomial time.

## Sources

- V. Gkatzelis, D. Halpern, N. Shah, "Resolving the Optimal Metric Distortion Conjecture", FOCS 2020, arXiv:2004.07447 (not read; unverified).
