# Injectivity of a closed reaction network from its fully open extension

Let $\mathcal{N}$ be a chemical reaction network with a finite set of $n$ species $S_1, \dots, S_n$ and finitely many reactions $y_r \to y'_r$ between complexes $y_r, y'_r \in \mathbb{N}^n$; reactions may be repeated, and reactions $y \to y$ are allowed. Let $\Gamma \subseteq \mathbb{R}^n$ be the span of the reaction vectors $y'_r - y_r$, let $s = \dim \Gamma$, and for rate constants $\kappa = (\kappa_r)_r$ let

$$
f_\kappa(c) = \sum_r \kappa_r\, c^{y_r} (y'_r - y_r), \qquad c^y = \prod_{i=1}^n c_i^{y_i},
$$

be the mass-action species formation rate, with Jacobian $J_c(f_\kappa)$ at $c$. The network is *injective* when $f_\kappa(a) \ne f_\kappa(b)$ for all positive $\kappa$ and all distinct $a, b \in \mathbb{R}^n_{>0}$ with $a - b \in \Gamma$. A point $c$ is a *degenerate steady state* of $f_\kappa$ when $f_\kappa(c) = 0$ and $\ker J_c(f_\kappa) \cap \Gamma \ne \{0\}$.

**Every network.**

- If $\mathcal{N}$ is injective, then for every positive $\kappa$ any two points $a, b \in \mathbb{R}^n_{>0}$ with $f_\kappa(a) = f_\kappa(b) = 0$ and $a - b \in \Gamma$ are equal.
- $\mathcal{N}$ is injective if and only if $\ker J_c(f_\kappa) \cap \Gamma = \{0\}$ for all positive $\kappa$ and all $c \in \mathbb{R}^n_{>0}$.
- If $\mathcal{N}$ is injective, then for every positive $\kappa$ no $c \in \mathbb{R}^n_{>0}$ is a degenerate steady state of $f_\kappa$.

**Closed networks.** Suppose that $\mathcal{N}$ is *closed*, that is, $\Gamma \ne \mathbb{R}^n$. Let $O$ be the set of the indices $i$ for which $\mathcal{N}$ has no outflow reaction $S_i \to 0$, and let the *fully open extension* $\mathcal{N}^o$ of $\mathcal{N}$ have the reactions of $\mathcal{N}$ and one reaction $S_i \to 0$ for each $i \in O$. Let $g_\kappa(c) = f_\kappa(c) - \sum_{i \in O} c_i e_i$, with the standard basis vectors $e_i$; this is the species formation rate of $\mathcal{N}^o$ when all added outflow reactions have the rate constant $1$. Suppose that $\mathcal{N}^o$ is injective, for all positive rate constants on all its reactions. Then the following are equivalent, where in condition 2 the point $c \in \mathbb{R}^n_{>0}$ is fixed and arbitrary:

1. $\mathcal{N}$ is injective;
2. the polynomial $\det J_c(g_\kappa)$ in the variables $\kappa_r$ has a monomial of total degree $s$ with a nonzero coefficient;
3. $\ker J_c(f_\kappa) \cap \Gamma = \{0\}$ for some positive $\kappa$ and some $c \in \mathbb{R}^n_{>0}$;
4. there are a set $I \subseteq \{1, \dots, n\}$ with $n - s$ elements and $s$ reactions $u^j \to v^j$, $1 \le j \le s$, of the projected network $\mathcal{N}_I$ such that the vectors $u^j - v^j$ are linearly independent and the complexes $u^j$ are linearly independent. Here $\mathcal{N}_I$ is the network on the species with indices outside $I$ whose reactions are the pairs $\pi_I(y_r) \to \pi_I(y'_r)$, where $\pi_I$ forgets the coordinates in $I$; each pair is taken once, and the pair $0 \to 0$ is left out.

## Remarks

- For an injective network, a steady state with a zero coordinate can be degenerate. The network with the single reaction $2A \to 2B$ is closed and injective, and its fully open extension is injective, but the Jacobian of $f_\kappa(a, b) = \kappa a^2 (-2, 2)$ vanishes at the steady states with $a = 0$.
- If $\mathcal{N}$ is not closed, the four conditions are still equivalent whenever $\mathcal{N}^o$ is injective.
- The two-site phosphorylation cycle with mass-action kinetics is not injective, consistent with its known multistationarity. For suitable rate constants one stoichiometric class $(c + \Gamma) \cap \mathbb{R}^n_{>0}$ contains three positive steady states, by the case $n = 2$ of [Lower bound on the number of positive steady states of the n-site futile cycle](../../../../chemical-reaction-network-theory/multisite-phosphorylation/at-least-n-1-or-n-steady-states-in-the-n-site-futile-cycle.md), and an injective network has at most one in each class.

These remarks are not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

For distinct $a, b \in \mathbb{R}^n_{>0}$ with $f_\kappa(a) = f_\kappa(b)$ and $a - b = \gamma \in \Gamma$, take the logarithmic means $c_i = (a_i - b_i)/\log(a_i/b_i)$, read as $a_i$ when $a_i = b_i$; then $a^y - b^y$ has the sign of $\sum_i y_i \gamma_i / c_i$, and rescaling rate constants converts the difference into a Jacobian kernel vector, and conversely.

For a closed network let $d = n - s$, and let $\omega^1, \dots, \omega^d$ be a reduced basis of the conservation laws, that is, a basis of the orthogonal complement of $\Gamma$ for which there are indices $i_1, \dots, i_d$ such that $\omega^j$ has the coordinate $1$ at $i_j$ and $0$ at the other $i_k$. Replacing, for each $j$, the row $i_j$ of the Jacobian $J_c(f_\kappa)$ by $\omega^j$ gives an *extended Jacobian*, whose determinant is the degree-$s$ part of $(-1)^d \det J_c(g_\kappa)$ as a polynomial in the $\kappa_r$. Injectivity of $\mathcal{N}^o$ forces all nonzero coefficients of that polynomial to share a sign, so the degree-$s$ part is either identically zero or never zero for positive $\kappa$ and $c$, which gives the equivalence of 1, 2 and 3.

(derived here from the prerequisites)

For $a, b \in \mathbb{R}^n_{>0}$ let $c_i = (a_i - b_i) / \log(a_i / b_i)$ when $a_i \ne b_i$, and $c_i = a_i$ when $a_i = b_i$. Then $\sum_i y_i (a_i - b_i) / c_i = \log(a^y / b^y)$ has the sign of $a^y - b^y$, so after a change of the positive rate constants $f_\kappa(a) - f_\kappa(b)$ is the image of $a - b$ under the Jacobian at $c$, and conversely. This gives the characterisation by the Jacobian.

For the closed case let $E$ be the diagonal matrix with the entry $1$ at the indices in $O$ and $0$ elsewhere, so that $J_c(g_\kappa) = J_c(f_\kappa) - E$. If $i \notin O$, then $e_i \in \Gamma$. So $J_c(g_\kappa)$ maps $\Gamma$ to itself and acts as $-1$ on $\mathbb{R}^n / \Gamma$, and the part of degree $s$ of $\det J_c(g_\kappa)$ is $(-1)^{n-s} D$, where $D$ is the determinant of $J_c(f_\kappa)$ restricted to $\Gamma$. By injectivity of $\mathcal{N}^o$, the determinant of $J_c(f_\kappa) - tE$ restricted to $\Gamma$ is nonzero for all $t > 0$, all positive $\kappa$ and all $c \in \mathbb{R}^n_{>0}$. So it has one sign, and by letting $t \to 0$ one sees that $D$ does not take both signs. As a function of the numbers $\kappa_r c^{y_r}$ and $1 / c_i$, $D$ is affine in each variable, and such a function that takes only one sign on the positive orthant and vanishes at one of its points vanishes identically. Hence $D$ is either zero for all positive $\kappa$ and $c$ or for none, which gives the equivalence of 1, 2 and 3. Condition 4 expresses that $D$ is not identically zero, through its values when $s$ of the first variables and $s$ of the second are $1$ and the others are $0$.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Preclusion of switch behavior in networks with mass-action kinetics", Applied Mathematics and Computation 219 (2012), 1449–1467, <https://doi.org/10.1016/j.amc.2012.07.048>; numbering as in arXiv:1109.5149: Section 5 (Jacobian characterization of injectivity) and Theorem 9.1 with Corollary 9.2.
