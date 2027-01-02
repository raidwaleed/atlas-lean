# Jerison normative representative consumer

If income is always distributed to maximize a social welfare function, aggregate demand has a symmetric negative semidefinite Slutsky matrix. The source's converse, which recovers a welfare function from such Slutsky properties under regularity conditions, is an expansion target here, not part of the statement.

**Setting.** Households $h=1,\dots,H$ have locally nonsatiated preferences represented by utilities, with single-valued $C^2$ demands $f^h(p,m)$ that exhaust the budget, $p\cdot f^h(p,m)=m$, and indirect utilities $v^h$. A $C^1$ distribution rule $m_h=\rho_h(p,M)$ with $\sum_h\rho_h=M$ gives aggregate demand $F(p,M)=\sum_hf^h(p,\rho_h(p,M))$ and aggregate Slutsky matrix $S_F=D_pF+(D_MF)F^{\top}$. The rule is optimal for a welfare function $W$, strictly increasing, if $\rho(p,M)$ maximizes $W(v^1(p,m_1),\dots,v^H(p,m_H))$ subject to $\sum_hm_h=M$.

**Theorem (Samuelson 1956; Jerison 1994).**

1. If the rule is optimal for a concave, strictly increasing $W$ and individual utilities are concave, then $S_F$ is symmetric and negative semidefinite.
Thus optimal redistribution is sufficient for aggregate Slutsky symmetry and negative semidefiniteness.

**A converse under additional assumptions.** The following special case is derived here; it is not the converse of the cited work, whose exact hypotheses have not been checked. Suppose that prices and total income range over all strictly positive values, and that household $h$ needs exactly the bundle $b_hz_h$ to attain utility $z_h\ge0$, for a fixed nonzero vector $b_h\ge0$, so that at all positive prices this bundle is its unique cheapest way to reach $z_h$. Suppose also that the rule gives every household positive income and selects every strictly positive profile of utilities at some $(p,M)$. If $S_F$ is symmetric and negative semidefinite, then the rule is optimal for a strictly increasing welfare function, which need not be concave or continuous. Under the assumptions of the setting alone this converse fails, even for smooth rules with positive incomes.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)
- [Indirect utility function](../../compensating-variation/indirect-utility.md)

## Proof depends on

- [Samuelson's social indifference curves theorem](samuelson-social-indifference-curves.md)

## Expansion

- An optimal rule makes aggregate demand the Marshallian demand of the social utility of Samuelson's theorem, whose Slutsky matrix is symmetric and negative semidefinite.
- Target, the converse, whose regularity conditions have to be spelled out first: express symmetry of the aggregate Slutsky matrix as integrability conditions for implied welfare weights on households.
- Integrate those conditions to construct the welfare function and compare welfare under a given rule with optimal rules using the asymmetric and positive parts of the aggregate matrix.
- The special case: by the Hurwicz–Uzawa integrability theorem, a utility $U$ rationalizes $F$, with a unique maximizer on every budget set. Put $B(z)=\sum_hb_hz_h$: a profile $z$ of utilities is feasible at $(p,M)$ exactly when $p\cdot B(z)\le M$, and the selected profile has $B(z)=F(p,M)$. So the rule maximizes $W(z)=\exp(U(B(z)))$ on strictly positive profiles, extended by $W(z)=-\sum_h\exp(-z_h)$ to profiles with a zero entry. This $W$ is strictly increasing: if $z'\le z$ and $z'\ne z$, then at a point where the rule selects $z$, the profile $z'$ costs strictly less, so $U(B(z'))<U(B(z))$ by uniqueness.

## Sources

- [Jerison (1994), Optimal income distribution rules and representative consumers, Review of Economic Studies 61](https://doi.org/10.2307/2297917)
- [Samuelson (1956), Social indifference curves, Quarterly Journal of Economics 70](https://doi.org/10.2307/1884510)
