# Noncommutative symmetric functions are the graded dual of quasisymmetric functions

Let $k$ be a commutative ring with identity. A composition is a finite sequence $\alpha = (\alpha_1, \dots, \alpha_r)$ of positive integers, with $r \ge 0$; its degree is $\alpha_1 + \cdots + \alpha_r$.

- For a composition $\alpha$ let $M_\alpha = \sum_{i_1 < \cdots < i_r} x_{i_1}^{\alpha_1} \cdots x_{i_r}^{\alpha_r}$, a formal power series in the variables $x_1, x_2, \dots$ over $k$, with $M_\varnothing = 1$. Let $\mathrm{QSym}$ be the free $k$-module with basis the $M_\alpha$. It is closed under the product of power series. Its coproduct is the $k$-linear map with $\Delta M_\alpha = \sum_{i=0}^{r} M_{(\alpha_1, \dots, \alpha_i)} \otimes M_{(\alpha_{i+1}, \dots, \alpha_r)}$, and its counit $\varepsilon$ is the $k$-linear map with $\varepsilon(M_\varnothing) = 1$ and $\varepsilon(M_\alpha) = 0$ for $\alpha \ne \varnothing$.
- Let $\mathrm{NSym}$ be the free associative $k$-algebra on generators $H_1, H_2, \dots$, with $H_n$ of degree $n$ and $H_0 = 1$. Its coproduct and counit are the algebra homomorphisms with $\Delta H_n = \sum_{i=0}^{n} H_i \otimes H_{n-i}$ and $\varepsilon(H_n) = 0$ for $n \ge 1$. It has the basis of the products $H^\alpha = H_{\alpha_1} \cdots H_{\alpha_r}$, with $H^\varnothing = 1$.

Both are [connected graded Hopf algebras](../../../Algebra/associative-algebras/antipode-of-a-hopf-algebra/unipotence-from-commuting-degree-one-elements/connected-graded-hopf-algebra.md) over $k$, and they are graded dual to each other: the bilinear pairing with $\langle M_\alpha, H^\beta \rangle = 1$ if $\alpha = \beta$ and $0$ otherwise satisfies, for all $f, g \in \mathrm{QSym}$ and $h, h' \in \mathrm{NSym}$,

$$\langle fg, h \rangle = \langle f \otimes g, \Delta h \rangle, \qquad \langle f, h h' \rangle = \langle \Delta f, h \otimes h' \rangle, \qquad \langle 1, h \rangle = \varepsilon(h), \qquad \langle f, 1 \rangle = \varepsilon(f),$$

where $\langle f \otimes g, h \otimes h' \rangle = \langle f, h \rangle \langle g, h' \rangle$.

## Expansion

Let $\beta = (\beta_1, \dots, \beta_s)$. The coefficient of $M_\beta$ in $M_\alpha M_\gamma$ is that of $x_1^{\beta_1} \cdots x_s^{\beta_s}$. It counts the pairs of vectors $a, c$ of nonnegative integers with $a + c = \beta$ that become $\alpha$ and $\gamma$ when their zeros are left out. Expanding $\Delta H^\beta = \prod_i \sum_{a_i + c_i = \beta_i} H_{a_i} \otimes H_{c_i}$ shows that the coefficient of $H^\alpha \otimes H^\gamma$ is the same number. The product of the $H^\alpha$ joins two compositions and the coproduct of the $M_\alpha$ cuts one, which gives the second identity. It is direct that $\mathrm{NSym}$ is a connected graded bialgebra, and the bialgebra axioms pass to $\mathrm{QSym}$ through the pairing. A connected graded bialgebra has an antipode, defined by recursion on the degree. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Malvenuto and Reutenauer for the duality of quasisymmetric and noncommutative symmetric functions, compare the statement with it, the ground ring included, and give the place.

## Depends on

- [Connected graded Hopf algebra](../../../Algebra/associative-algebras/antipode-of-a-hopf-algebra/unipotence-from-commuting-degree-one-elements/connected-graded-hopf-algebra.md)

## Proof depends on

None.

## Sources

- C. Malvenuto and C. Reutenauer, "Duality between quasi-symmetric functions and the Solomon descent algebra", *Journal of Algebra* 177 (1995), 967–982 (not read; unverified).
- I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon, "Noncommutative symmetric functions", *Advances in Mathematics* 112 (1995), 218–348 (not read; unverified).
