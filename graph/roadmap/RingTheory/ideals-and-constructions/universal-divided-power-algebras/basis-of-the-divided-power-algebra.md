# A basis of a module gives a basis of its divided power algebra

Let $R$ be a commutative ring with identity, let $M$ be a free $R$-module with a basis $(b_i)_{i \in I}$, where the index set $I$ may be empty or infinite, and let $\Gamma_R(M)$ be the [divided power algebra](generators-and-relations-for-the-divided-power-a.md) of $M$, with its generators $D_n(x)$ for $x \in M$ and $n \ge 0$. Then the products

$$\prod_{i \in I} D_{e(i)}(b_i),$$

one for each function $e \colon I \to \mathbb N$ with $e(i) = 0$ for all but finitely many $i$, form a basis of the $R$-module $\Gamma_R(M)$. Each product is finite, because $D_0(b_i) = 1$.

## Expansion

The relations of $\Gamma_R(M)$ write each generator $D_n(x)$, and each product of generators, as a linear combination of the displayed products. For the linear independence, let $G$ be the free $R$-module on symbols $b^{(e)}$ with the product

$$b^{(e)} b^{(f)} = \prod_{i \in I} \binom{e(i) + f(i)}{e(i)} \, b^{(e + f)},$$

which is commutative and associative. The elements $\sum_e \prod_i r_i^{e(i)} \, b^{(e)}$ of $G$, with the sum over the $e$ whose values add up to $n$, satisfy the relations required of $D_n\bigl(\sum_i r_i b_i\bigr)$. This gives a homomorphism of algebras $\Gamma_R(M) \to G$ that takes the displayed product for $e$ to $b^{(e)}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Roby's article for the basis of the divided power algebra of a free module, compare the statement with it and give the place.

## Depends on

- [Generators and relations for the divided power algebra](generators-and-relations-for-the-divided-power-a.md)

## Proof depends on

None.

## Sources

- N. Roby, "Lois polynomes et lois formelles en théorie des modules", *Annales scientifiques de l'École Normale Supérieure* (3) 80 (1963), 213–348 (not read; unverified).
- P. Berthelot and A. Ogus, *Notes on Crystalline Cohomology*, Princeton University Press, 1978 (not read; unverified).
