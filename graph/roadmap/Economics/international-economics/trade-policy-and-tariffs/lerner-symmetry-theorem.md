# Lerner symmetry theorem

An economy produces and consumes an exportable good $x$ and an importable good $m$. Let $Y\subseteq\mathbb R^2$ be its set of production plans, $U:\mathbb R^2\to\mathbb R$ the utility of a representative consumer, $p^*_x,p^*_m\in\mathbb R$ given world prices, and $t\gt 0$ a tax rate.

At domestic prices $(q_x,q_m)$ and lump-sum revenue $T$, a production plan $y=(y_x,y_m)$ and a consumption bundle $c=(c_x,c_m)$ form a *border-tax equilibrium* when all of the following hold:

1. $y\in Y$, and $y$ maximizes $q_xy'_x+q_my'_m$ over $y'\in Y$;
2. $c_x,c_m\ge 0$ and $q_xc_x+q_mc_m\le q_xy_x+q_my_m+T$, and $c$ maximizes $U$ over the bundles $c'$ with $c'_x,c'_m\ge 0$ that satisfy the same budget inequality;
3. trade is balanced at world prices, $p^*_x(y_x-c_x)=p^*_m(c_m-y_m)$.

The pair $(y,c)$ is an *equilibrium under the import tariff* at rate $t$ when this holds with

$$(q_x,q_m)=(p^*_x,\,(1+t)p^*_m),\qquad T=tp^*_m(c_m-y_m),$$

and an *equilibrium under the export tax* at rate $t$ when it holds with

$$(q_x,q_m)=\Big(\frac{p^*_x}{1+t},\,p^*_m\Big),\qquad T=\frac{t}{1+t}p^*_x(y_x-c_x).$$

**Theorem.** The pair $(y,c)$ is an equilibrium under the import tariff at rate $t$ if and only if it is an equilibrium under the export tax at rate $t$.

## Remarks

The source's claims beyond the statement above. An import tariff and an export tax at the same ad valorem rate have identical real effects. Precisely, in the [two-good economy with border taxes](two-good-border-tax-economy.md), with revenue returned lump sum, fix a rate $t\gt 0$. A production plan $y$, consumption bundle $c$, and world prices $(p^*_x,p^*_m)$ form an equilibrium under the import tariff at rate $t$ if and only if they form an equilibrium under the export tax at rate $t$. Domestic prices under the export tax are the tariff domestic prices scaled by $1/(1+t)$:

$$\Big(\frac{p^*_x}{1+t},\,p^*_m\Big)=\frac{1}{1+t}\big(p^*_x,\,(1+t)p^*_m\big),$$

so domestic relative prices, production, consumption, and trade flows coincide. In this model world prices can also be endogenous, and no sign is asked of the bundles. The proof below applies: the foreign market-clearing equations contain only world prices and net trades.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

Fix an allocation $(y,c)$ satisfying balanced trade. Let $q=(p^*_x,(1+t)p^*_m)$ be the tariff domestic prices, with revenue $T=tp^*_m(c_m-y_m)$. The export-tax domestic prices are $q'=q/(1+t)$, with revenue $T'=\frac{t}{1+t}p^*_x(y_x-c_x)$. Balanced trade gives $p^*_x(y_x-c_x)=p^*_m(c_m-y_m)$, hence

$$T'=\frac{T}{1+t}.$$

- Producers: maximizing $q'\cdot y'$ over $y'\in Y$ is the same problem as maximizing $q\cdot y'$, since the objective is scaled by a positive constant.
- Consumers: the budget inequality $q'\cdot c'\le q'\cdot y+T'$ is the tariff inequality $q\cdot c'\le q\cdot y+T$ divided by $1+t$, so the budget sets and the optimal choices agree.
- Revenue: each regime's revenue condition holds at $(y,c)$ by the identity $T'=T/(1+t)$.
- Trade balance is stated at world prices and in terms of $y$ and $c$, so it is the same condition in both regimes.

The equivalence also holds for the triples $(y,c,p^*)$ in the linked model with endogenous world prices. At each candidate $p^*$, the foreign offer curve sees the same world prices and the same net trades $y_x-c_x$ and $c_m-y_m$ in both regimes. Adding the same foreign market-clearing equations to both sides of the equivalence therefore preserves it.

## Sources

- A. P. Lerner, *The Symmetry between Import and Export Taxes*, *Economica* 3(11):306–313, 1936, [doi:10.2307/2549223](https://doi.org/10.2307/2549223), for the original symmetry result; no section or page locator is given because the article was not read (not read; unverified).
- Arnaud Costinot and Iván Werning, *The Lerner Symmetry Theorem: Generalizations and Qualifications*, NBER Working Paper 23427, May 2017, [doi:10.3386/w23427](https://doi.org/10.3386/w23427), Section 2.2, Theorem 1 (a reform that scales every cross-border tax factor $1+t$ and $1+s$ of one country by a common $\eta\gt 0$, with lump-sum transfers adjusted, leaves the set of equilibrium allocations unchanged, proved by keeping that country's after-tax prices fixed and dividing the untaxed prices abroad by $\eta$), and Section 2.3 (Lerner's case: an import tariff $t$ replaced by an export tax with seller factor $1+s=1/(1+t)$, that is $\eta=1/(1+t)$, is neutral). Dividing every price in that construction by $1+t$ gives the description above, with world prices unchanged and domestic prices scaled by $1/(1+t)$.
- Arnaud Costinot and Iván Werning, *Lerner Symmetry: A Modern Treatment*, *American Economic Review: Insights* 1(1):13–26, 2019, [doi:10.1257/aeri.20170006](https://doi.org/10.1257/aeri.20170006), the published version of the working paper above; no locator is given because this version was not read (not read; unverified).
- Martín Uribe, *Lecture On The Optimal Tariff*, lecture note dated February 6, 2026, Columbia University, [columbia.edu](https://columbia.edu/~mu2166/optimal_tariff.pdf), Section 1: Definition 1 and Proposition 1 (Lerner symmetry), for a two-country economy with two goods, gross import and export taxes, revenue rebated lump sum, balanced trade, and world prices determined in equilibrium by the foreign economy, in which the equilibrium allocation and the domestic and world relative prices depend on the two taxes only through their product, so an import tariff and an export tax at the same rate give the same equilibrium.
