# Evolutionary stability of ideal free natal dispersal

The matrix criterion and continuous-time stability results below are stated in Lean without proof.

Let $I$ be a finite set of patches, possibly empty. For a nonnegative matrix indexed by $I$, irreducibility means that the directed graph of its positive entries has a path of positive length between every ordered pair of vertices, including a vertex and itself.

**Key inequality.** A nonnegative real matrix $A=(a_{ij})_{i,j\in I}$ is line-sum-symmetric (each row sum equals the corresponding column sum) if and only if

$$
\sum_{i,j} a_{ij} \frac{x_i}{x_j} \ge \sum_{i,j} a_{ij} \quad \text{for every } x\in\mathbb R^I\text{ with all }x_i>0.
$$

For irreducible line-sum-symmetric $A$, equality holds for such an $x$ if and only if $x_i=x_j$ for all $i,j$.

**Continuous-time competition model.** Two populations with densities $u_i,v_i$ differ only in their natal dispersal matrices $d,D$. Put $z_i=u_i+v_i$. Their equations are

$$
\begin{aligned}
\dot u_i &= s_i(z_i)\sum_j d_{ij}f_j(z_j)u_j-m_i(z_i)u_i,\\
\dot v_i &= s_i(z_i)\sum_j D_{ij}f_j(z_j)v_j-m_i(z_i)v_i.
\end{aligned}
$$

Use the density assumptions of the [source–sink model](source-sink-dichotomy-for-natal-dispersal-models.md):

- (A1) A dispersal matrix is nonnegative and irreducible, with each column summing to one.
- (A2) The functions $s_i,f_i,m_i:\mathbb R\to\mathbb R$ are continuous and positive on $[0,\infty)$. There $s_i,f_i$ are nonincreasing and $m_i$ is nondecreasing.
- (A3) The map $x\mapsto xf_i(x)$ is strictly increasing on $[0,\infty)$.
- (A4) The fitness $g_i=s_if_i/m_i$ is strictly decreasing on $[0,\infty)$ and tends to a limit below one at infinity.

A strategy $d$ is ideal free at $u^*$ if $\sum_j d_{ij} f_j(u_j^*)u_j^*=f_i(u_i^*)u_i^*$ for every $i$.

Write $X=\mathbb R^I\times\mathbb R^I$ and $C=\{w\in X:w\ge 0\}$, with componentwise order. Consider all trajectories $w=(u,v):\mathbb R\to X$ that stay in $C$ for $t\ge 0$ and satisfy the equations at every $t\ge 0$, with a two-sided derivative even at zero. Global asymptotic stability of $a$ among specified initial data means that every such trajectory from those data tends to $a$ as $t\to\infty$, and for each $\varepsilon>0$ there is $\delta>0$ such that every such trajectory starting within $\delta$ of $a$ stays within $\varepsilon$ of $a$ for all $t\ge 0$, in the maximum norm.

**Stability statements.** Assume (A2)–(A4) and that $D$ satisfies (A1). For items 1 and 2, assume also that $d$ satisfies (A1) and that every patch is a source: $g_i(0)>1$. Take any $u^*$ with $u_i^*>0$ and $g_i(u_i^*)=1$ for every $i$.

1. If $d$ is ideal free at $u^*$ and $D$ is not, then $(u^*,0)$ is globally asymptotically stable among initial data in $C$ with $u(0)\ne 0$.
2. If both strategies are ideal free at $u^*$, the zeros of the right-hand side in $C$ are $(0,0)$ and the segment $E=\{(\alpha u^*,(1-\alpha)u^*):0\le\alpha\le 1\}$. Suppose further that $f_i,s_i,m_i$ are continuously differentiable on $[0,\infty)$ and $f_i'(x)+s_i'(x)-m_i'(x)<0$ for every $i$ and $x\ge 0$, using right derivatives at zero. Then $E$ is an attractor and each trajectory in its basin converges to a single point of $E$, in the precise sense below.
3. Instead, let the resident be sedentary ($d$ is the identity) and suppose $g_i(0)<1$ for at least one patch. Take any $u^*$ with $u_i^*>0$ and $g_i(u_i^*)=1$ wherever $g_i(0)>1$, and $u_i^*=0$ elsewhere. Then $(u^*,0)$ is globally asymptotically stable among initial data with $u_i(0)>0$ and $v_i(0)>0$ for every $i$.

For the attraction and convergence assertions in item 2, take any map $\Phi:\mathbb R\times X\to X$ such that, for every $p\in C$, $\Phi(0,p)=p$ and $t\mapsto\Phi(t,p)$ is a trajectory as above. For $B\subseteq C$ write

$$
\omega_\Phi(B)=\bigcap_{T\ge 0}\overline{\{\Phi(t,p):t\ge T,\ p\in B\}}.
$$

For every such $\Phi$ there is a compact $K\subseteq C$ containing a relative neighborhood of each point of $E$ in $C$ with $\omega_\Phi(K)=E$. For every $p\in C$ with $\omega_\Phi(\{p\})\subseteq E$, there is a $q\in E$ such that $\omega_\Phi(\{p\})=\{q\}$ and $\Phi(t,p)\to q$ as $t\to\infty$.

## Remarks

The source's claims beyond the statement above. In item 3 the sedentary resident wins because irreducible dispersal necessarily loses offspring to sinks (Section 3.2, Theorem 5) (not read; unverified). The corresponding statement for an ideal free resident is stated as a conjecture (Section 3.2, Conjecture 1) (not read; unverified).

**A target of this page, not a result: item 3 in discrete time.** Let $u(t),v(t)\in\mathbb R^I$ for $t=0,1,2,\dots$ be nonnegative and satisfy the equations above with $u_i(t+1)-u_i(t)$ and $v_i(t+1)-v_i(t)$ in place of the derivatives, where $d$ is the identity. Assume that $D$ satisfies (A1), that (A2) and (A4) hold with $m_i\le 1$, that every $s_i$ is constant, so that settlement survival does not depend on density, and that $x\mapsto s_i(x)f_i(x)x+(1-m_i(x))x$ is strictly increasing on $[0,\infty)$ for every $i$. Let $g_i(0)<1$ for at least one patch, and let $u^*$ be as in item 3. Show that $(u^*,0)$ is globally asymptotically stable among initial data with $u_i(0)>0$ and $v_i(0)>0$ for every $i$.

## Proof sketch

The source's proof of item 1 (Lemmas 5.1 and 5.2) (not read; unverified). At $(u^*,0)$ the linear equation for a rare invader has growth rate zero, so the invasion rate alone does not decide stability. The proof applies the line-sum-symmetric inequality to the offspring-flow matrix $(d_{ij} f_j(u_j^*) u_j^*)$ of the ideal free resident twice: to show that the two-species system has no positive (coexistence) equilibrium (Lemma 5.1), and that the semi-trivial equilibrium $(0, v^*)$ of the invader alone is unstable whenever it exists (Lemma 5.2). With $(0,0)$, $(u^*,0)$ and $(0,v^*)$ the only nonnegative equilibria, the theory of strongly monotone (competitive) dynamical systems, available through the structure ensured by (A3), forces convergence to $(u^*, 0)$ in continuous time whenever $u(0) \ne 0$. Because dispersal and demography enter multiplicatively (dispersal acts on newborns), these results require new methods compared with models of lifelong (breeding) dispersal, where they enter additively.

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314 (2016): Definition 3.1 (ideal free dispersal strategy), Theorem 2 (line-sum-symmetric matrices), Theorems 3 and 4 (evolutionary stability and neutrality of ideal free strategies), Section 3.2 (Theorem 5 and Conjecture 1, sedentary residents in source–sink landscapes) (not read; unverified). <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144 (not read; unverified), <https://doi.org/10.1016/j.mbs.2016.11.003>.
