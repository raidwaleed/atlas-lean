# Proximal mediation formula for a discrete mediator

Let `false` and `true` denote exposure levels 0 and 1, and let the mediator take
values in a nonempty countable space `𝒮` with measurable singletons. Under consistency,
positivity, latent exchangeability, cross-world independence, the four proxy independences,
and completeness, observed bridges `h₁(w,m,x)` and `h₀(w,x)` also solve the latent equations
with `Z` replaced by `U`. Consequently `E[Y(1,M(0))] = ∫∫ h₀(w,x) dF(w|x) dF(x)`, with
the displayed natural direct and indirect effect refinements. These substitute the identified
cross-world mean into the effect definitions; identification of the two own-world means is
separate, as noted in Section 2.1 of the source.

Mediator positivity says that, almost surely, the conditional mediator law given `(A,U,X)`
gives every mediator value positive mass. The source states the outcome assumptions for each
fixed mediator value `m`; for a discrete mediator these suffice. Joint measurability of
`(m,ω) ↦ Ypot a m ω`
for each exposure level makes the cross-world outcome compositions measurable. All other value
spaces may be non-atomic standard Borel spaces. Completeness is imposed within fixed
`(M,X)` strata in arm 1 and fixed `X` strata in arm 0, as explained in the source's supplement,
rather than pooled over strata. Measurability, square-integrability of the bridge-equation
variables, and integrability of the target means make explicit the function class and finite
expectations used in the conditional-expectation argument. No uniqueness of either bridge is
assumed.

## Proof sketch

Completeness lets one pass from the observable equations conditional on $Z$ to the latent equations conditional on $U$: their
difference is a function of $U$ whose conditional mean given $Z$ vanishes. Conditional on $(U, X)$ the classical assumptions of
Pearl's mediation formula hold, and $h_1$ plays the role of $E(Y\mid U, A=1, M, X)$ integrated against the mediator law under
$A = 0$, which the nested bridge $h_0$ encodes; averaging $h_0(W,X)$ over $(W, X)$ then averages over $U$. (Dukes, Shpitser and Tchetgen
Tchetgen 2023, published edition: Assumptions 1–6, Theorem 1 and Equations 2–6 (not read; unverified).)

## Remarks

The source's claims beyond the statement above. They are not in the declaration of this page. The conditions for a general mediator and the arguments are derived here.

**No unmeasured confounding.** When $U$ is constant, the latent bridge equations give Pearl’s mediation formula $\psi=\int\sum_{m\in\mathcal S} E[Y\mid A=1,M=m,X=x]\Pr(M=m\mid A=0,X=x)\,dF_X(x)$. Indeed, given $X$, the proxy conditions make the law of $W$ the same in both arms and at each mediator value. Thus the first latent equation identifies the average of $h_1(W,m,X)$ with the arm-1 regression, and the second averages it over the arm-0 mediator distribution. Integrating over $X$ gives the formula. The natural direct and indirect contrasts are respectively $\psi-E[Y\{0,M(0)\}]$ and $E[Y\{1,M(1)\}]-\psi$.

**General mediator.** The same latent equations and $\psi=E[h_0(W,X)]$ hold for a mediator with values in a standard Borel space that has positive conditional densities given $(A,U,X)$ relative to a common $\sigma$-finite measure, with stratum-wise completeness and the same integrability conditions, provided the outcome regressions admit jointly measurable versions that are valid also at random mediator values. Specifically, require $E[Y\mid Z,A=1,M,U,X]=E[Y\mid A=1,M,U,X]=\mu_1(M,U,X)$ in arm 1 and $E[Y(1,M(0))\mid M(0),U,X]=\mu_1(M(0),U,X)$. The proxy and completeness argument then applies in almost every stratum, and the positive densities carry its first equation over from arm 1 to the law of $(M(0),U,X)$; integrate $\mu_1$ against the arm-0 mediator law and average over $(U,X)$. With $U$ constant this gives $\psi=\int\int E[Y\mid A=1,M=m,X=x]\,dF(m\mid A=0,X=x)\,dF_X(x)$.

Derived here: assertions about the outcome for each fixed $m$ alone are not enough in the general case. Let $A$ be a fair coin, let $M(0)$ and $M(1)$ be independent of each other and of $A$ and uniform on $[0,1]$, let the other variables be constant, and let $Y(0,m)=0$ and $Y(1,m)=\mathbf 1\{m=M(0)\}$. For each fixed $m$, $Y(1,m)=0$ almost surely, and all observed outcomes vanish almost surely, but the target $E[Y\{1,M(0)\}]$ is $1$. The second condition on $\mu_1$ fails in this case.

Derived here: the declaration asks that every $Y\{a,M(a')\}$ is integrable. For $\psi$ the argument uses this for $Y\{1,M(0)\}$ only, and for a contrast also for the own-world outcome in it, $Y\{0,M(0)\}$ or $Y\{1,M(1)\}$; $Y\{0,M(1)\}$ is not used.

## Sources

- O. Dukes, I. Shpitser and E. J. Tchetgen Tchetgen, "Proximal mediation analysis", Biometrika (2023), Assumptions 1–6, Theorem 1 and Equations 2–6, https://doi.org/10.1093/biomet/asad015. The preprint https://arxiv.org/abs/2109.11904 states the identification result as Theorem 2.1; its Supplementary Material, "Completeness" and "Proof of Theorem 2.1", specifies the stratum-wise interpretation.
