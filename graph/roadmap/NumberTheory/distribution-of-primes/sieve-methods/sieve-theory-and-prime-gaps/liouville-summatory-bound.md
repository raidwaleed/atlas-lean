# Prime number theorem for the Liouville function with logarithmic savings

For real $y\ge 1$ write $L(y)=\sum_{1\le m\le y}\lambda(m)$, where the sum is
over integers, $\lambda(m)=(-1)^{\Omega(m)}$ and $\Omega(m)$ counts prime
factors with multiplicity, with $\Omega(1)=0$. For every real $A>0$
there is a constant $C_A>0$ such that for every real $y\ge 2$,

$$
|L(y)|\le C_A\,\frac{y}{(\log y)^A}.
$$

Here and below $\log$ denotes the natural logarithm.

## Depends on

None.

## Proof depends on

- [Prime number theorem with error term for Chebyshev's theta](../../prime-number-theorem/error-term-in-the-prime-number-theorem/prime-number-theorem-chebyshev-theta-err.md): with $\varepsilon=1/10$, $|\theta(v)-v|\le C_1v\exp(-\sqrt{\log v})$ for $v\ge v_1$.
- [Bound for the difference of the two Chebyshev functions](../../prime-number-theorem/psi-sub-theta-le-sqrt-add-cbrt.md): $\psi(v)-\theta(v)\le1.387\sqrt v+26v^{1/3}$, and $\psi-\theta\ge0$ (Mathlib, `Chebyshev.theta_le_psi`).
- El Marraki's hypothesis is on $\rho(v)=\psi(v)-\lfloor v\rfloor=(\theta(v)-v)+(\psi(v)-\theta(v))+(v-\lfloor v\rfloor)$, with $0\le v-\lfloor v\rfloor<1$. With $R=2$, for $\log v\ge2$ we have $(\log v/2)^{1/4}\ge1$, $\exp(-\sqrt{\log v})\le\exp(-\sqrt{\log v/2})$, and $\sqrt v=v\exp(-\tfrac12\log v)\le v\exp(-\sqrt{\log v/2})$, as $\tfrac12\log v\ge\sqrt{\log v/2}$; so $|\rho(v)|\le Bv(\log v/2)^{1/4}\exp(-\sqrt{\log v/2})$ for $v\ge v_0=\max(v_1,e^2)$ with $B=C_1+1.387+26+1$, using $v^{1/3}\le\sqrt v$ and $1\le\sqrt v$ for $v\ge1$ (plain text).
- [El Marraki's bound for the Mertens function with every logarithmic power](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/mertens-function-and-explicit-bounds/mertens-all-powers-of-el-marraki-pnt.md): for every $k$ there are $C>0$ and $x_0\ge2$ with $|M(x)|\le Cx/(\log x)^k$ for $x\ge x_0$, where $M(x)=\sum_{n\le x}\mu(n)$.
- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md): for $x\ge0$, $|M(x)|\le\sum_{n\le x}|\mu(n)|\le\lfloor x\rfloor\le x$, as $|\mu|\le1$ (Mathlib, `Finset.abs_sum_le_sum_abs`, `Nat.floor_le`); every argument $y/d^2$ used below is positive.
- [The Liouville function as a sum over square divisors](liouville-function-as-a-sum-over-square-divisors.md): $\lambda=\mu*\mathbf 1_{\square}$, so with $N=\lfloor y\rfloor$, $L(y)=\sum_{n\le N}\mathbf 1_{\square}(n)\,M(N/n)=\sum_{d\le\sqrt y}M(y/d^2)$ (Mathlib, `ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`, `Nat.floor_div_natCast`), reindexing the squares $n=d^2\le N$ by $d\le\lfloor\sqrt y\rfloor$ through the bijection $d\mapsto d^2$ (plain text).
- For $d\le y^{1/4}$ and $y\ge x_0^2$: $y/d^2\ge\sqrt y\ge x_0$ and $\log(y/d^2)\ge\tfrac12\log y$ (Mathlib, `Real.log_sqrt`, `Real.log_le_log`), so these terms contribute at most $2^kCy(\log y)^{-k}\sum_d d^{-2}\le2^kC(\pi^2/6)\,y/(\log y)^k$ (Mathlib, `hasSum_zeta_two`).
- For $d>y^{1/4}$: $|M(y/d^2)|\le y/d^2$, and with $Y=y^{1/4}$ the large $d$ range over the interval $(\lfloor Y\rfloor,\lfloor\sqrt y\rfloor+1)$, so $\sum_dd^{-2}\le2/(\lfloor Y\rfloor+1)\le2/Y$ (Mathlib, `sum_Ioo_inv_sq_le`, `Nat.lt_floor_add_one`); these terms contribute at most $2y^{3/4}$, and $y^{3/4}\le y/(\log y)^A$ for $y\ge Y_1$, as $(\log y)^A=o(y^{1/4})$ (Mathlib, `isLittleO_log_rpow_rpow_atTop`).
- With $k=\lceil A\rceil$, $(\log y)^k\ge(\log y)^A$ for $\log y\ge1$ (Mathlib, `Real.rpow_le_rpow_of_exponent_le`); and for $2\le y\le Y_0=\max(x_0^2,e,Y_1)$, $|L(y)|\le y\le(\log Y_0)^A\,y/(\log y)^A$ up to the factor $\max(1,(\log2)^{-A})$, so a single $C_A$ covers all $y\ge2$ (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

The bound is derived here from the linked results. For the definition only:
[Mathlib, `ArithmeticFunction.liouville`, lines 28–36](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ArithmeticFunction/Liouville.lean#L28-L36).
