# Equilibria and local stability of the fear–refuge–cooperation predator–prey model

**Model.** Prey $N(t)$ and predators $P(t)$ satisfy

$$\dot N=\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\qquad \dot P=\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

where $g(P)=(1-mP)(1+cP)$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1,k_2$ measure fear, $\alpha_1\in(0,1)$ is the conversion efficiency and the last term is saturating (Michaelis–Menten) harvesting with effort $E$. All parameters are positive; the model is used on $N\ge0$, $0\le P<1/m$, where $g>0$. The right sides are taken on all of $\mathbb R^2$, with a quotient with denominator $0$ read as $0$.

An equilibrium is called *locally exponentially stable* if there are $\rho,C,\lambda>0$ such that every solution on $t\ge0$ that starts at a distance $d<\rho$ from it has, for all $t\ge0$, a distance of at most $Ce^{-\lambda t}d$ from it. It is called *unstable* if it is not Lyapunov stable.

**Theorem.**

(1) Every solution on $t\ge0$ that starts with $N\ge0$ and $0\le P<1/m$ keeps these bounds, and $N$ or $P$ stays positive if it starts positive.

(2) $E_0=(0,0)$ is an equilibrium, with Jacobian eigenvalues $r_0-r_1$ and $-(d_1+q/c_1)$. It is locally exponentially stable if $r_0<r_1$ and unstable if $r_0>r_1$.

(3) A prey-only equilibrium $(N,0)$ with $N>0$ exists if and only if $r_0>r_1$, and it is then $E_1=(N_1,0)$ with $N_1=(r_0-r_1)/r_2$. When the other parameters are fixed, $E_1$ is locally exponentially stable for all $r_0>r_1$ that are close enough to $r_1$.

(4) Let $r_0>r_1$. The Jacobian eigenvalues at $E_1$ are $-(r_0-r_1)$ and the predator invasion rate

$$\lambda_P=\frac{\alpha_1\alpha N_1}{a+N_1}-d_1-\frac{q}{c_1}.$$

The equilibrium $E_1$ is locally exponentially stable if $\lambda_P<0$ and unstable if $\lambda_P>0$. The rate $\lambda_P$ is negative if and only if

$$(r_0-r_1)\,[c_1(d_1-\alpha\alpha_1)+q]+a r_2\,(c_1d_1+q)>0,$$

and positive if and only if the left side is negative.

(5) Let $E^*$ be an equilibrium with $N>0$ and $0<P<1/m$, and let $J$ be the Jacobian at $E^*$. If $-\operatorname{tr}J>0$ and $\det J>0$, then $E^*$ is locally exponentially stable.

See [Hopf bifurcation in the fear–refuge–cooperation predator–prey model](hopf-bifurcation-in-the-fear-refuge-cooperation-model.md) for periodic solutions near an interior equilibrium, and [Permanence of the seasonal fear–refuge–cooperation predator–prey model](permanence-of-the-seasonal-fear-refuge-cooperation-model.md) for periodic coefficients.

## Remarks

An interior equilibrium $E^*$, when it exists, is unstable if $A_1=-\operatorname{tr}J(E^*)<0$ or $A_2=\det J(E^*)<0$: the right sides are smooth near $E^*$, and $J(E^*)$ then has an eigenvalue with positive real part. The source's Theorem 1(3) prints "iff" for the stability of $E^*$ under $A_1>0$ and $A_2>0$ (not read; unverified). For asymptotic stability the "only if" fails at a supercritical Hopf point, such as the source's $r_{0h1}=0.4233$ for its Table 1 values: there $A_1=0<A_2$, and $E^*$ is still asymptotically stable.

The exchange of stability between $E_0$ and $E_1$ in (2) and (3) is a transcritical bifurcation at $r_0=r_1$. If $\lambda_P>0$, the predator can invade; at $\lambda_P=0$ the linearization at $E_1$ does not decide.

The source's Theorem 1(2) says only that $E_1$ is stable if two conditions hold, which it prints as $c_1(d_1-\alpha\alpha_1)-q>0$, $(r_0-r_1)[c_1(d_1-\alpha\alpha_1)-q]+ar_2(c_1d_1-q)>0$. The condition $\lambda_P<0$ is the second of these inequalities with $+q$ in place of $-q$: multiplying $\lambda_P<0$ by $c_1r_2(a+N_1)>0$ and substituting $N_1=(r_0-r_1)/r_2$ yields exactly the inequality in (4). Harvesting always lowers the predator growth rate.

## Proof sketch

(outline; not compared with the source's proof)

At $P=0$ the fear factors equal $1$, $g(0)=1$ and the harvesting term has derivative $q/c_1$, so the Jacobian at $(N,0)$ is upper triangular; its diagonal gives the eigenvalues above. Multiplying $\lambda_P<0$ by $c_1(a r_2+r_0-r_1)>0$ and using $a+N_1=(ar_2+r_0-r_1)/r_2$ yields the explicit inequality. The interior statement is the planar [Routh–Hurwitz criterion](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md).

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), model (1) and Theorem 1 (autonomous model), <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
