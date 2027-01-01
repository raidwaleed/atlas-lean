# Characterization of truthful mechanisms for single-minded bidders

Let $I$ be a set of bidders and $G$ a set of goods, each finite or infinite. Every bidder is [single-minded](single-minded-bidders-and-combinatorial-auction-mechanisms.md): its type is a pair $(T,v)$ of a nonempty finite set $T\subseteq G$ and a real number $v\ge0$, and if it receives a set $A$ of goods and pays $p$, its utility is $v-p$ when $T\subseteq A$ and $-p$ otherwise. A report is a pair $(S,b)$ of the same kind, a request and a bid.

Consider a deterministic mechanism that assigns to each profile of reports a finite set of winners and a real payment of each bidder. Each winner receives exactly its request, and each loser receives nothing. The requests of the winners may be pairwise disjoint, as in an exact allocation, but this is not required.

Assume nonnegative payments, zero payment on a loss, and ex-post individual rationality at truthful reports: when all bidders report their types, no bidder has negative utility. The mechanism is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md) for joint reports of bundle and bid **if and only if** the following hold for each bidder and each fixed profile of the other reports:

1. If $(S,b)$ wins, then $(S',b')$ wins for every nonempty $S'\subseteq S$ and $b'>b$.
2. Every winning report $(S,b)$ pays $c(S)=\inf D(S)$, where $D(S)$ is the set of winning nonnegative bids on this same request. There is no winning-payment requirement for a request that never wins.

## Remarks

**The source's claims beyond the statement above.**

Blumrosen and Nisan, Lemma 11.9 (Lemma 1.9 in the authors' copy of the chapter, read here), state for single-minded bidders that a mechanism under which losing bidders pay $0$ is incentive compatible exactly when it meets two conditions, (i) Monotonicity: a bidder winning with bid $(S^*_i, v^*_i)$ still wins with any $v'_i > v^*_i$ and any nonempty $S'_i \subseteq S^*_i$, the other bids being held fixed; (ii) Critical Payment: a winning bidder pays the critical value, the infimum of the $v'_i \ge 0$ for which $(S^*_i, v'_i)$ wins. This is the lemma in the reading of this page: requests are nonempty and bids nonnegative, the smaller request may be the same request, and the least value with which a bidder would still win is taken to be the infimum, because a bid equal to this infimum need not win. As given here, the lemma names neither nonnegative payments nor individual rationality, and its "only if" direction is false if either of them is dropped, as the next paragraph shows.

Derived here: the "if" direction needs neither of these two assumptions, but the "only if" direction needs both. Take one bidder who wins with every report. If it always pays $1$, the mechanism is incentive compatible and its payments are nonnegative, but a bidder of value $0$ has utility $-1$. If it always pays $-1$, the mechanism is incentive compatible and individually rational, but its payments are negative. In both cases $\inf D(S)=0$ is not the payment.

At a finite cutoff the outcome at equality may be either win or loss. For example (derived here), one bidder may win exactly at the bids $b\ge1$, or exactly at the bids $b>1$, and pay $1$ when it wins. The statement is about truthful **utility**, not a unique best report.

## Proof sketch

Write $c(S)=\inf D(S)$ when $D(S)$ is nonempty.

*The conditions suffice.* A bidder of type $(T,v)$ that reports its type has nonnegative utility: a loser gets $0$, and a winner gets $v-c(T)\ge0$, as $v\in D(T)$. Let it report $(S,b)$ instead. If this report loses, its utility is $0$. If it wins and $T\not\subseteq S$, its utility is $-c(S)\le0$. If it wins and $T\subseteq S$, its utility is $v-c(S)$. For every $b'\in D(S)$ and $\varepsilon>0$, condition 1 gives $b'+\varepsilon\in D(T)$, so $c(T)\le c(S)$. If the truthful report wins, it gives $v-c(T)\ge v-c(S)$. If it loses, no bid below $v$ is in $D(T)$ by condition 1, so $v\le c(T)\le c(S)$, and the other report gives at most $0$.

*Condition 1 is necessary.* Let $(S,b)$ win, and let $(S',b')$ lose with $S'$ nonempty, $S'\subseteq S$ and $b'>b$. By individual rationality the payment for $(S,b)$ is at most $b$. So a bidder of type $(S',b')$ gains at least $b'-b>0$ by reporting $(S,b)$.

*Condition 2 is necessary.* Two winning bids for the same request $S$ pay the same amount $p$, since a bidder of either type could report the other. By individual rationality $p$ is at most every winning bid, so $p\le c(S)$. If $p<c(S)$, take $z$ with $p<z<c(S)$. Then $z\ge0$, because $p\ge0$, and the report $(S,z)$ loses. A bidder of type $(S,z)$ would gain $z-p>0$ by reporting a winning bid for $S$.

## Sources

- L. Blumrosen and N. Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, Lemma 11.9, pp. 274–275 (the characterization; the text proves sufficiency); read in the authors' copy of the chapter, <https://www.cs.huji.ac.il/w~noam/bn-ca.pdf>, where it is Lemma 1.9.
- D. Lehmann, L. I. O’Callaghan and Y. Shoham, “Truth revelation in approximately efficient combinatorial auctions”, *Journal of the ACM* 49(5), 2002, §9, Lemmas 9.1–9.5 and Theorem 9.6 (sufficiency under the stronger condition that shrinking the request preserves a win even at the same bid, $b'=b$).
