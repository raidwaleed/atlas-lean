# Agreements on subsidies alone in the Horn–Maggi–Staiger model

In the [Horn–Maggi–Staiger model](horn-maggi-staiger-model.md), consider an agreement that constrains only the subsidy, fixing $s=\bar s(\sigma,\gamma,\alpha)$ for some measurable function $\bar s$ of the state (possibly constant), while leaving the tariff $\tau$ to Home's discretion. Suppose (labelled hypotheses) that almost surely

1. a noncooperative equilibrium exists, and one, $N=(\tau^N,s^N)$, is fixed in each state;
2. exactly one tariff maximizes $W(\cdot,\bar s)$ among the tariffs that are nonprohibitive with the subsidy $\bar s$: Home's best response $\tau^R(\bar s)$; write $A=(\tau^R(\bar s),\bar s)$;
3. at positive prices $d(\cdot;\alpha)$ and $X$ are continuously differentiable with $d'<0<X'$, and Foreign's exports $E^*$ are strictly increasing;
4. the prices $p^*$, $p$ and $q$ are positive at all policy pairs near $N$ and near $A$, and at every policy pair with the subsidy $s^N$ whose imports lie between the imports at $N$ and at $A$.

Suppose also that global welfare $W^g$ is integrable at $N$ and at $A$, so that both expectations below exist. Recall that the model asks Home's welfare $W$ to be concave on the entire policy plane for every $\sigma>0$, every $\gamma>0$ and every real $\alpha$, not only near $N$ and $A$; the proof below uses this.

**Theorem.** $E\,W^g(A)\le E\,W^g(N)$: such an agreement does not raise expected global welfare above its value at the noncooperative equilibrium. If its contracting cost $c_sn_s+c_p$ is positive, it is not an optimal agreement.

## Proof sketch

Fix a state in which hypotheses 1–4 hold, write $u$ for $u(\cdot;\alpha)$, $d$ for $d(\cdot;\alpha)$ and $s^\circ=\sigma-\gamma$. For a policy pair $P=(\tau,s)$ let $r=p^*$, $p=r+\tau$ and $q=p+s$ be its prices, $D=d(p)$ and $S=X(q)$ Home's demand and supply, and $m=D-S=E^*(r)$ its imports; call $P$ positive if $r$, $p$ and $q$ are positive. At a positive pair let $a=X'(q)$, $b=-d'(p)$ and $h=a/(a+b)$, and let $L(q)$ be the labor input behind $X(q)$.

1. *Optimality.* Demand and supply are optimal choices at positive prices, so there $p\mapsto u(d(p))$ has the derivative $p\,d'(p)$ and $q\mapsto L(q)$ the derivative $q\,X'(q)$, and Foreign's welfare satisfies $W^*(r_2)-W^*(r_1)\ge E^*(r_1)(r_2-r_1)$ for $r_1,r_2>0$.
2. *Welfare in volumes.* At a positive pair, $W=V-rm$ with $V=u(D)-L(q)+\sigma S-\gamma D$.
3. *Imports are convex.* Demand, supply and the world price do not involve $\sigma$ and $\gamma$, and $W=W_0+\sigma S-\gamma D$ with $W_0$ free of them. Since $W$ is concave on the whole plane for every $\sigma,\gamma>0$, letting $\sigma\to\infty$ in $W/\sigma$ and $\gamma\to\infty$ in $W/\gamma$ shows that $S$ is concave and $D$ convex on the whole plane. So $m$ is convex and continuous, and each set $\{m\le\nu\}$ is convex.
4. *Local structure.* At a fixed subsidy, between positive pairs a higher tariff gives lower imports and a lower world price, and a pair has at most one positive clearing price. So near a positive pair the pair with subsidy $s$ and imports $\nu$ is $(p(\nu,s)-r(\nu),s)$, where $p(\nu,s)$ solves $d(p)-X(p+s)=\nu$ and $E^*(r(\nu))=\nu$, with $\partial p/\partial s=-h$ and $\partial p/\partial\nu=-1/(a+b)$.
5. *The noncooperative subsidy is $s^\circ$.* Along the pairs near $N$ with the imports of $N$, $V$ has a local maximum at $s^N$, and by steps 1 and 4 its derivative in $s$ is $\frac{ab}{a+b}(s^\circ-s)$. So $s^N=s^\circ$.
6. *Suppose that $A$ has more imports than $N$.* Then $\bar s\ne s^N$, since otherwise $A=N$. On the line $s=s^N$ imports are convex in $\tau$ and decrease near $\tau^N$, so they decrease on $(-\infty,\tau^N]$ without bound, and exactly one pair $B$ on this line with $\tau^B<\tau^N$ has the imports of $A$; the pairs between $B$ and $N$ are positive by hypothesis 4. For imports $\nu$ between a level $\mu$ just below the imports of $A$ and the imports of $A$, let $A_\nu$ (subsidy $\bar s$, near $A$) and $B_\nu$ (subsidy $s^N$, between $B$ and $N$) be the pairs with imports $\nu$; they have the same world price.
7. *Comparison.* The convex set $\{m\le\nu\}$ contains $A_\nu$ and $B_\nu$. Comparing its chord from $A_\nu$ to $B_\nu$ with the curve of the pairs with imports $\nu$ through $A_\nu$ gives $p(B_\nu)\ge p(A_\nu)+h\,(\bar s-s^N)$, with $h$ taken at $A_\nu$.
8. *Contradiction.* At a fixed subsidy $s$, $\partial V/\partial\nu=p-\gamma+(s-s^\circ)h$ by steps 1 and 4, so by steps 5 and 7 it is at least as large at $B_\nu$ as at $A_\nu$. Integrating from $\mu$ to the imports of $A$, and subtracting the same terms $r(\nu)\nu$ on both sides, gives $W(B)-W(B_\mu)\ge W(A)-W(A_\mu)>0$, the last because $A$ is Home's only best response. But $B_\mu$ lies between $B$ and $N$ on the line $s=s^N$, where $W$ is concave and $W(N)\ge W(B)$; so $W(B_\mu)\ge W(B)$, a contradiction. Hence the imports at $A$ are at most those at $N$.
9. *Welfare.* Then $p^*(A)\le p^*(N)$, so $W^*(N)\ge W^*(A)$ by step 1, and $W(N)\ge W(A)$ because $N$ is a noncooperative equilibrium and $A$ is nonprohibitive. Adding gives $W^g(A)\le W^g(N)$ in almost every state, and taking expectations gives the inequality. With a positive contracting cost, the agreement with no clauses, which costs nothing and has the noncooperative policies as a choice rule, does strictly better, so the agreement is not optimal.

## Depends on

- [Horn–Maggi–Staiger model of trade agreements with contracting costs](horn-maggi-staiger-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts", *American Economic Review* 100(1):394–419, 2010, <https://doi.org/10.1257/aer.100.1.394>: Section I.D, Proposition 1, and the Appendix, proof of Proposition 1. (Read in the published version.)
