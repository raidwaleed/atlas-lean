# Urban–satellite metapopulation SIR model and its threshold

**Model.** An urban centre $W$ and satellite cities $1, \dots, n$ host SIR dynamics with births $b_x \ge 0$,
not all zero, common death rate $d > 0$, recovery rate $\gamma \ge 0$ and $\beta_W, \beta_i > 0$. Because of their population sizes, the urban centre
has standard incidence $\beta_W S_W I_W / N_W$ and each satellite mass-action incidence
$\beta_i S_i I_i$. Individuals move from $W$ to city $i$ at rate $m_{iW}$ and back at rate $m_{Wi}$,
independently of disease status:

$$I_W' = \frac{\beta_W S_W I_W}{N_W} - (\gamma + d) I_W + \sum_{i=1}^{n} \bigl(m_{Wi} I_i - m_{iW} I_W\bigr), \qquad
I_i' = \beta_i S_i I_i - (\gamma + d) I_i + m_{iW} I_W - m_{Wi} I_i ,$$

and analogously for $S$ and $R$, where $N_x = S_x + I_x + R_x$. Let $M$ be the movement matrix (off-diagonal entries $m_{Wi}$ in row
$W$ and $m_{iW}$ in row $i$, column sums zero). If all $m_{iW}, m_{Wi} > 0$, then $M$ is irreducible,
$-(M - cI)$ is a nonsingular M-matrix with $-(M - cI)^{-1} \gg 0$ for every $c > 0$, and the city
populations converge to $N^* = -(M - dI)^{-1} b \gg 0$, where $b = (b_x)_x$. The **limiting system** is the system for
$(S_x, I_x)_x$ in which $N_W$ is replaced by its limit $N_W^*$; it does not involve $R$.

**Next-generation matrices.** At the disease-free equilibrium,

$$F = \operatorname{diag}\bigl(\beta_W,\ \beta_1 N_1^*, \dots, \beta_n N_n^*\bigr), \qquad V = (\gamma + d) I - M,
\qquad \mathcal{R}_0 = \rho(F V^{-1}).$$

**Theorem.** Consider the limiting system and assume all $m_{iW}, m_{Wi} > 0$, so that $M$ is irreducible. If $\mathcal{R}_0 \le 1$, the disease-free equilibrium $S = N^*$, $I = 0$ is globally asymptotically stable in the positively invariant set
$\Gamma = \{(S_W, I_W, S_1, I_1, \dots, S_n, I_n) \in \mathbb R_{\ge 0}^{2n+2} : S_W + I_W + \sum_i (S_i + I_i) \le \sum_x b_x/d,\ S_x \le N_x^* \text{ for all } x\}$;
if $\mathcal{R}_0 > 1$, it is unstable, the infection is uniformly persistent for the solutions in
$\Gamma$ with $I(0) \ne 0$, and an endemic equilibrium exists.

**Proposition (localization).** Let $\mathcal{R}_0^W = \beta_W/(\gamma + d)$ and
$\mathcal{R}_0^i = \beta_i N_i^{**}/(\gamma + d)$ be the reproduction numbers of the isolated cities,
with $N_i^{**} = b_i/d$ the isolated equilibrium population. If $N_i^* = N_i^{**}$ for all $i$, then

$$\min\{\mathcal{R}_0^W, \mathcal{R}_0^1, \dots, \mathcal{R}_0^n\} \le \mathcal{R}_0 \le
\max\{\mathcal{R}_0^W, \mathcal{R}_0^1, \dots, \mathcal{R}_0^n\}.$$

## Remarks

**The full system.** Derived here: the theorem also holds for the full system with $R$, for nonnegative initial data with $N_W(0)>0$: the disease-free equilibrium $S=N^*$, $I=R=0$ is globally asymptotically stable if $\mathcal R_0\le1$; if $\mathcal R_0>1$, it is unstable, the infection is uniformly persistent for the solutions with $I(0)\ne0$, and an endemic equilibrium exists. Indeed $N'=b+(M-d\,\mathrm{Id})N$, so $N(t)\to N^*$ exponentially. Let $q\gg0$ be a left Perron vector of $F-V$ with eigenvalue $s$, which has the sign of $\mathcal R_0-1$. Since $S_W\le N_W$ and $S_i\le N_i$, $L=q^{\mathsf T}I$ satisfies $L'\le(s+Ce^{-dt})L$ for some constant $C$. For $s\le0$ this gives stability and a limit of $L$; on the limit set $N=N^*$ and $L$ is constant, and if $I\ne0$ there, then $I\gg0$ and $S_x < N_x^*$, so $L$ would decrease; hence $I\to0$. For $s>0$, $L'\ge\frac s2L$ near the disease-free equilibrium, and the theory of uniform persistence gives the rest; another way is to replace $N(t)$ by its limit $N^*$ and to use the theory of asymptotically autonomous systems. An endemic equilibrium of the limiting system, with the value of $R$ for which the equations of $R$ vanish, is one of the full system. The theorem and this remark also hold if some or all of $\beta_W,\beta_i$ are $0$: this argument uses only that $M$ is irreducible.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Nonsingular M-matrix](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-nonsingular-mmatrix.md)
- [Unstable mode of the infected subsystem exactly when $R_0 > 1$](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-iff-one-lt-r0.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

Global stability uses a Lyapunov function built from the Perron vector. Since $V$ is an irreducible
M-matrix, $V^{-1} \gg 0$ and $V^{-1}F \gg 0$ is primitive, with the same spectrum as $FV^{-1}$; let
$w \gg 0$ be its left Perron vector, $w V^{-1} F = \mathcal{R}_0 w$, equivalently
$w F^{-1} V = \mathcal{R}_0^{-1} w$. With $L = w F^{-1} I$ (that is, weights $w_W/\beta_W$ and
$w_i/(\beta_i N_i^*)$), the bounds $S_W \le N_W^*$ and $S_i \le N_i^*$ in $\Gamma$ give

$$L' \le w F^{-1}(F - V) I = \bigl(1 - \mathcal{R}_0^{-1}\bigr)\, w\, I \le 0 \quad (\mathcal{R}_0 \le 1),$$

and LaSalle's principle finishes the argument. For $\mathcal{R}_0 > 1$ the
disease-free equilibrium repels the solutions in $\Gamma$ with $I(0) \ne 0$, and the theory of uniform
persistence gives the last part of the theorem. The births must not all vanish: for $b = 0$,
$N^* = 0$, and the incidence in $W$ is not defined at $N^*$. For the
localization, every column sum of $V$ equals $\gamma + d$, so $\mathbf{1}^{T} V^{-1} F$ is exactly the
vector of isolated-city reproduction numbers, and the spectral radius of a nonnegative matrix lies
between its smallest and largest column sums. Mobility therefore averages local transmission: under this population condition the coupled system
is supercritical whenever every city is, and subcritical whenever every city is.

## Sources

- J. Arino, S. Portet, "Epidemiological implications of mobility between a large urban centre and
  smaller satellite cities", Journal of Mathematical Biology 71 (2015) 1243-1265, model (1),
  Lemma 1, Propositions 1-3, Eqs. (8)-(14) and Theorems 1-2,
  <https://doi.org/10.1007/s00285-014-0854-z> (PMC7080072).
- M. Y. Li, Z. Shuai, "Global stability of an epidemic model in a patchy environment", Canadian
  Applied Mathematics Quarterly 17 (2009) 175-187.
