# The divided power algebra of the dual of a finite free module $M$ is the graded dual of the symmetric algebra of $M$

Let $R$ be a commutative ring with identity, let $M$ be a free $R$-module with a finite basis, and let $M^* = \operatorname{Hom}_R(M, R)$. For $n \ge 0$ let $\operatorname{Sym}^n(M)$ be the [part of degree $n$](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/grading-by-degree.md) of the symmetric algebra of $M$. Let $\Gamma^n(M^*)$ be the $R$-submodule of the [divided power algebra](generators-and-relations-for-the-divided-power-a.md) of $M^*$ that is spanned by the products $D_{n_1}(\varphi_1) \cdots D_{n_k}(\varphi_k)$ with $k \ge 0$, $\varphi_1, \dots, \varphi_k \in M^*$ and $n_1 + \cdots + n_k = n$, where the empty product, for $k = 0$, is $1$.

Then for each $n \ge 0$ there is exactly one $R$-linear map $\theta_n \colon \Gamma^n(M^*) \to \operatorname{Hom}_R(\operatorname{Sym}^n(M), R)$ such that, for all such products and all $m_1, \dots, m_n \in M$,

$$\theta_n\bigl(D_{n_1}(\varphi_1) \cdots D_{n_k}(\varphi_k)\bigr)(m_1 \cdots m_n) = \sum_{(S_1, \dots, S_k)} \prod_{j=1}^{k} \prod_{i \in S_j} \varphi_j(m_i),$$

where the sum runs over the sequences of pairwise disjoint sets $S_1, \dots, S_k$ with union $\{1, \dots, n\}$ and $|S_j| = n_j$ for every $j$. Moreover $\theta_n$ is an isomorphism.

In particular, for $u \in \Gamma^p(M^*)$, $v \in \Gamma^q(M^*)$ and $m_1, \dots, m_{p+q} \in M$,

$$\theta_{p+q}(uv)(m_1 \cdots m_{p+q}) = \sum_{S} \theta_p(u)\Bigl(\prod_{i \in S} m_i\Bigr) \, \theta_q(v)\Bigl(\prod_{i \notin S} m_i\Bigr),$$

where $S$ runs over the subsets of $\{1, \dots, p+q\}$ with $p$ elements.

## Expansion

The last formula, read as a definition, gives a commutative and associative product on the direct sum of the modules $\operatorname{Hom}_R(\operatorname{Sym}^n(M), R)$. For this product, the functionals $m_1 \cdots m_n \mapsto \varphi(m_1) \cdots \varphi(m_n)$ satisfy the relations required of $D_n(\varphi)$, which gives the maps $\theta_n$. Let $b_1, \dots, b_r$ be a basis of $M$ and $\beta_1, \dots, \beta_r$ the dual basis. Then $\theta_n$ takes the products $D_{e_1}(\beta_1) \cdots D_{e_r}(\beta_r)$ with $e_1 + \cdots + e_r = n$, which form a basis of $\Gamma^n(M^*)$, to the basis dual to the monomials $b_1^{e_1} \cdots b_r^{e_r}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Berthelot and Ogus's book for the duality between divided powers and symmetric powers of a finite free module, compare the statement with it and give the place.

## Depends on

- [Generators and relations for the divided power algebra](generators-and-relations-for-the-divided-power-a.md)
- [The symmetric algebra is graded by degree](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/grading-by-degree.md)

## Proof depends on

- [A basis of a module gives a basis of its divided power algebra](basis-of-the-divided-power-algebra.md)
- [A basis of a module gives a monomial basis of its symmetric algebra](../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/monomial-basis.md)

## Sources

- P. Berthelot and A. Ogus, *Notes on Crystalline Cohomology*, Princeton University Press, 1978 (not read; unverified).
- N. Roby, "Lois polynomes et lois formelles en théorie des modules", *Annales scientifiques de l'École Normale Supérieure* (3) 80 (1963), 213–348 (not read; unverified).
