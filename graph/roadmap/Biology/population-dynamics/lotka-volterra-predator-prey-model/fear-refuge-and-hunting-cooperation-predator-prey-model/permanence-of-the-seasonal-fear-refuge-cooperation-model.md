# Permanence of the seasonal fear–refuge–cooperation predator–prey model

Consider the equations of [Equilibria and local stability of the fear–refuge–cooperation predator–prey model](equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md) with continuous, positive, $\omega$-periodic functions $r_0,k_1,k_2,m,c,E$ of time in place of these constants, and write $f^M=\max f$ and $f^L=\min f$. The other parameters are positive constants, with $\alpha_1<1$. Put

$$M_1=\frac{r_0^M-r_1}{r_2},\qquad b=\frac{r_0^L-r_1}{r_2},\qquad m_1=\frac{\dfrac{m^Lr_0^L}{m^L+k_1^M}-r_1-\dfrac{\alpha}{a\,m^L}\Bigl(1+\dfrac{c^M}{m^L}\Bigr)}{r_2\Bigl(1+\dfrac{k_2^M}{m^L}\Bigr)}.$$

Call a solution on $t\ge0$ *admissible* if $N(0)>0$, $P(0)>0$ and $m(t)P(t)\le1$ for all $t\ge0$.

**Theorem.**

(1) Every admissible solution satisfies $\limsup_{t\to\infty}N(t)\le\max(0,M_1)$ and $\limsup_{t\to\infty}P(t)\le1/m^L$.

(2) If $m_1>0$, every admissible solution satisfies $\liminf_{t\to\infty}N(t)\ge m_1$.

(3) If $r_0^L>r_1$ and

$$\alpha_1\alpha b>(a+b)\Bigl(d_1+\frac{q}{c_1}\Bigr),$$

then there is $\delta>0$ such that every admissible solution satisfies $\liminf_{t\to\infty}N(t)\ge\delta$ and $\liminf_{t\to\infty}P(t)\ge\delta$.

**Corollary.** The system is permanent, that is, the conclusions of (1) and (3) hold, if

$$\frac{m^Lr_0^L}{m^L+k_1^M}>r_1+\frac{\alpha}{m^L}\Bigl(1+\frac{c^M}{m^L}\Bigr),\qquad \alpha_1\alpha\mu_1>(a+M_1)\Bigl(d_1+\frac{q}{c_1}\Bigr),$$

where $\mu_1$ is the fraction $m_1$ with $\frac{\alpha}{m^L}$ in place of $\frac{\alpha}{a\,m^L}$. These two inequalities are the condition in Eq. (13) of the source; they imply the assumptions of (3).

If $m$ is constant, the condition $mP(t)\le1$ for all $t\ge0$ holds as soon as $mP(0)<1$.

In words, $m_1>0$ says that a lower bound for the fear-reduced birth rate per prey (fear evaluated at the predator cap $1/m^L$) exceeds $r_1$ plus an upper bound for the predation rate per prey. The second assumption of (3) says that the conversion per predator at the prey density $b$, in the limit of few predators, exceeds natural mortality $d_1$ plus the bound $q/c_1$ for harvesting per predator.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 3 the source also states an explicit positive lower bound for $\liminf P$ (not read; unverified).

## Depends on

- [Equilibria and local stability of the fear–refuge–cooperation predator–prey model](equilibria-and-permanence-of-the-fear-refuge-cooperation-model.md)

## Proof depends on

None.

## Proof sketch

Since $mP\le1$, the predation term is not negative, and $\dot N\le N(r_0^M-r_1-r_2N)$ gives the upper bound for $N$ by comparison with a logistic equation. From $P\le1/m\le1/m^L$ and

$$\frac{\alpha\,g(P)\,P}{a+g(P)N}\le\frac{\alpha\,(1+cP)\,P}{a}\le\frac{\alpha}{a\,m^L}\Bigl(1+\frac{c^M}{m^L}\Bigr),$$

the growth rate $\dot N/N$ is at least $r_2(1+k_2^M/m^L)(m_1-N)$, which gives (2).

For (3), if $N$ stays small, then $P$ becomes small within a time that does not depend on the solution, and then $N$ grows, since $r_0^L>r_1$. So $N$ is at least a number $\nu>0$ at some time, and in any later stretch below $\nu$ it falls at most by a fixed factor; this gives a positive lower bound for $N$ at late times. From then on, if $P$ stays small, $N$ exceeds a number $b'<b$ with $\alpha_1\alpha b'>(a+b')(d_1+q/c_1)$ within a bounded time, and then $P$ grows. So $P$ is at least a number $\tau>0$ at some time, and in any later stretch below $\tau$ it falls at most by a fixed factor.

## Expansion

- Formalize the statement, derived here. The Sources compare it with Theorem 3 of the source.

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), model (1), and model (12) and the form of the conditions in Theorem 3 and Eq. (13), <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126 (not read; unverified). The statement and its proof are derived here. The condition in Eq. (13) of the source has $\frac{\alpha}{m^L}\bigl(1+\frac{c^M}{m^L}\bigr)$ where $m_1$ above has this term divided by $a$ (not read; unverified); the assumption $m(t)P(t)\le1$ is added here.
