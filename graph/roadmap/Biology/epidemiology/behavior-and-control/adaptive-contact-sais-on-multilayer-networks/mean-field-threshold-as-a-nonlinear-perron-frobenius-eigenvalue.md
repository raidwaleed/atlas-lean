# Mean-field threshold of adaptive-contact SAIS as a nonlinear Perron–Frobenius eigenvalue

Let $W_S$ and $W_A$ be nonnegative real contact matrices on a finite set of at least
two nodes, not necessarily symmetric. Assume the two-layer network is [M-connected](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/irreducibility-and-connectivity/is-mconnected.md):
start with singleton groups, link $J$ to $I$ when some $i$ in $I$ has a positive entry
in row $i$ from a node in $J$ in each matrix, and repeatedly group the strongly
connected components and apply the same link rule. One of the resulting graphs must
be strongly connected.

Let $\beta>0$, $\delta>0$ and $\kappa\ge 0$ be the infection, recovery and alerting
rates. Write $\tau=\beta/\delta$ and $\bar\kappa=\kappa/\beta$. A state consists of
infection and alert probability vectors $p,q$ with $p_i,q_i\ge 0$ and $p_i+q_i\le 1$
at each node. At equilibrium both of the following right-hand sides vanish:

$$\dot p_i=-\delta p_i+\beta(1-p_i-q_i)(W_Sp)_i+\beta q_i(W_Ap)_i.$$

$$\dot q_i=\kappa(1-p_i-q_i)(W_Sp)_i-\beta q_i(W_Ap)_i.$$

For $a>0$ define $F_a$ on nonnegative vectors by

$$F_a(z)_i=\frac{(W_Az)_i(W_Sz)_i}{a(W_Sz)_i+(W_Az)_i}.$$

The value is $0$ when the denominator vanishes, which happens exactly when both
matrix-vector entries vanish. Set $F_0(z)=W_Sz$ and write $F=F_{\bar\kappa}$. Then:

1. At every equilibrium, either $p=0$ or every $p_i$ is positive. In the positive case,
   $p_i/(1-p_i)=\tau(\bar\kappa+1) F(p)_i$ for every $i$.
2. $F$ maps the nonnegative cone into itself and is concave and positively homogeneous
   of degree one there. There is a unique positive unit vector $z$ and a unique real
   eigenvalue $\mu$ with $F(z)=\mu z$; moreover $\mu>0$. Unit norm here is Euclidean.
3. There is a unique real $\tau_c$ for which $z'=\tau_c(\bar\kappa+1) F(z')$ has a
   strictly positive solution $z'$. If $\tau\lt \tau_c$, every equilibrium has $p=0$.
   If $\tau>\tau_c$, an equilibrium exists with every $p_i>0$.
4. For each $c>0$ and positive Euclidean unit vector $z_0$, the iteration
   $z_{j+1}=(F(z_j)+c z_j)/\|F(z_j)+c z_j\|_2$ converges to $z$.
5. If $\kappa=0$, then $W_Sz=\mu z$ and every complex eigenvalue of $W_S$ has modulus
   at most $\mu$.
6. The matrix $W_A$ has a positive eigenvalue $r$ with a positive eigenvector, and
   every complex eigenvalue of $W_A$ has modulus at most $r$. For every $\varepsilon>0$
   there is $K\ge 0$ such that, whenever $a\ge K$ and $F_a(z')=\mu' z'$ for a positive
   vector $z'$, the distance from $1/((a+1)\mu')$ to $1/r$ is less than $\varepsilon$.

## Proof sketch

Setting $\dot q_i = 0$ expresses $q_i$ at an equilibrium through the infected neighbourhood sums; substituting into $\dot p_i = 0$ gives the relation in item 1. Positivity spreads from one positive node along links of the first graph of the M-connectivity construction, then from group to group along the links of the later graphs. $F$ is concave and positively homogeneous because $g(u,v) = uv/(u+v)$ is, composed with linear maps; M-connectivity is equivalent to the primitivity-type condition (the source's condition C2) under which a nonlinear Perron–Frobenius theorem for homogeneous concave maps yields the unique positive eigenvector, its positive eigenvalue and the convergence of the shifted power iteration. Dividing the equilibrium relation by $(W_Sp)_i$ and letting $\tau \downarrow \tau_c$, with $z_i = dp_i/d\tau$ at $\tau_c$, gives the eigenproblem of item 3, a second-order transition.

## Remarks

**Origin of the model.** The mean-field system is the first-order approximation, for $p_i = \Pr(i \text{ infected})$ and $q_i = \Pr(i \text{ alert})$, of the continuous-time Markov process in which each of the nodes is susceptible, alert or infected, with transitions S $\to$ I at rate $\beta \sum_j w^S_{ij}\mathbf 1\{j \in I\}$, S $\to$ A at rate $\kappa \sum_j w^S_{ij}\mathbf 1\{j \in I\}$, A $\to$ I at rate $\beta \sum_j w^A_{ij}\mathbf 1\{j \in I\}$ and I $\to$ S at rate $\delta$. The two matrices describe contacts: $W_S = [w^S_{ij}]$ for a node while it is susceptible and $W_A = [w^A_{ij}]$ for a node while it is alert ($w_{ij} > 0$ means $j$ can act on $i$). The switching contact network is thus a static two-layer network. Its threshold is that of the mean-field model, a lower bound for the threshold of the exact stochastic process. Here $\tau$ is the effective infection rate and $\bar\kappa$ the relative alerting rate.

**M-connectivity.** A strongly connected intersection graph (a link $j \to i$ when $w^S_{ij} > 0$ and $w^A_{ij} > 0$) gives M-connectivity ([M-connectivity from a strongly connected intersection graph](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/irreducibility-and-connectivity/is-mconnected-of-intersection.md)), and M-connectivity makes both layers strongly connected ([first layer](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/irreducibility-and-connectivity/refl-trans-gen-left.md), [second layer](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/irreducibility-and-connectivity/refl-trans-gen-right.md)).

**Extreme alerting rates.** At $\kappa = 0$, items 3 and 5 give $\tau_c = 1/\mu = 1/\lambda_1(W_S)$, the mean-field SIS threshold on the default layer; item 6 gives $\tau_c \to 1/\lambda_1(W_A)$ as $\bar\kappa \to \infty$.

**One node.** The source states its results for "a population of $N$ individuals" (Section 4.2) under M-connectivity (Assumption 1, Definition 5), with no lower bound on $N$; its condition C2 (Definition 3) is vacuous for $N = 1$, so its Lemma 5 and Theorem 4 together give, and its Corollary 1 uses, a positive eigenvalue there, which fails. The following is derived here, not stated in the source. For $N = 1$ the network is M-connected whatever the weights, but if $\bar\kappa > 0$ and $w^S_{11} = 0$ or $w^A_{11} = 0$, or if $\bar\kappa = 0$ and $w^S_{11} = 0$, then $F \equiv 0$, so every positive eigenvector has eigenvalue $0$, the threshold $1/((\bar\kappa + 1)\mu)$ is not defined, and no positive equilibrium exists for any $\tau$ (at an equilibrium with $p_1 > 0$, $\dot q_1 = 0$ forces $(1 - q_1 - p_1) w^S_{11} = 0$ when $w^A_{11} = 0$, and $q_1 w^A_{11} = 0$ when $w^S_{11} = 0$, and in both cases $\dot p_1 = -\delta p_1 < 0$). With $w^S_{11} = w^A_{11} = 0$, also $\lambda_1(W_S) = \lambda_1(W_A) = 0$, so neither $1/\lambda_1(W_S)$ nor $1/\lambda_1(W_A)$ is defined. If $\bar\kappa = 0$, $w^A_{11} = 0$ and $\tau w^S_{11} > 1$, every $q_1$ with $0 \le q_1 < 1 - 1/(\tau w^S_{11})$ gives the positive equilibrium $p_1 = 1 - q_1 - 1/(\tau w^S_{11})$, which for $q_1 > 0$ does not satisfy the relation in item 1. For $N = 0$ there is no vector with $\|z\|_2 = 1$. For $N \ge 2$, M-connectivity makes both layers strongly connected, so every node $i$ has $w^S_{ij_1} > 0$ and $w^A_{ij_2} > 0$ for some $j_1, j_2$. This is why the statement assumes at least two nodes.

**The shift of the iteration.** The source's Corollary 1 prints $\tau_c = 1/((\bar\kappa+1)(z^{*\mathsf T}F(z^*) - c))$. The following is derived here, not stated in the source. At the limit of the iteration in item 4, $F(z) = \mu z$ with $\|z\|_2 = 1$, so $z^{\mathsf T}F(z) = \mu$ and item 3 gives $\tau_c = 1/((\bar\kappa+1)\mu)$; the shift $c$ does not enter the threshold.

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during epidemics: a multilayer network formulation approach", *IEEE Transactions on Network Science and Engineering* 6(1) (2019), 16–30, Sections 3.1–3.2, 4.2–4.4, 5, 5.1 and 5.2: Definitions 3 and 5, Assumption 1, Eqs. (2)–(4) and (8)–(10), Lemma 4, Lemma 5, Theorem 4, Theorem 6 and Corollary 1. Section 5.1 distinguishes zero infection at every equilibrium below the threshold from the existence of an equilibrium with strictly positive infection probabilities above it. The spectral limits use the threshold from Eq. (8), which does not include the shift in the iteration from Corollary 1. <https://doi.org/10.1109/tnse.2017.2770091> (PMC7309295); read in its arXiv version, arXiv:1809.06060v1 (2018), with the same numbering, <https://arxiv.org/abs/1809.06060v1>.
