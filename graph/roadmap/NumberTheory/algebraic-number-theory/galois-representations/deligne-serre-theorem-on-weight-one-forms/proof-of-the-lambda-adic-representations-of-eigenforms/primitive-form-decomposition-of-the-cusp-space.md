# Decomposition of cusp forms into dilates of primitive forms

Let $N \ge 1$ and $k \ge 2$ be integers, and let $\varepsilon$ be a Dirichlet character modulo $N$ with
$\varepsilon(-1)=(-1)^k$. Write $S_k(N,\varepsilon)$ for the complex space of cusp forms of type
$(k,\varepsilon)$ on $\Gamma_0(N)$.

For each positive divisor $M$ of $N$ through which $\varepsilon$ factors, write $\varepsilon_M$ for the
character modulo $M$ satisfying $\varepsilon_M(a)=\varepsilon(a)$ for every integer $a$ coprime to $N$.
A basis of $S_k(N,\varepsilon)$ is the family

$$z \longmapsto g(dz),$$

indexed by all such $M$, all primitive forms $g$ of type $(k,\varepsilon_M)$ on $\Gamma_0(M)$ normalized
by the first Fourier coefficient $a_1(g)=1$, and all positive divisors $d$ of $N/M$. Thus each cusp
form has a unique expansion with one scalar coefficient for each triple $(M,g,d)$.

## Depends on

- [Cusp forms of type $(k,\varepsilon)$](../analytic-input-steps/proof-of-rankin-bound/type-submodule.md), for $S_k(N,\varepsilon)$
- [Primitive forms](../analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), for the normalized newforms
- [Raising the level](../analytic-input-steps/proof-of-rankin-bound/level-raise.md), here without the factor $d^{k-1}$
- [Basis of a vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Old forms](../analytic-input-steps/proof-of-rankin-bound/old-submodule.md), for the lower levels
- [The new subspace](../analytic-input-steps/proof-of-rankin-bound/mem-new-subspace.md), for the Petersson orthogonal complement
- [Finite dimensionality of cusp spaces](../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/spaces-of-modular-forms-on-arithmetic-subgroups/finite-dimensional-of-is-arithmetic-2.md)

## Expansion

The remaining inputs are the direct sum decomposition by images of the new subspaces under the maps
$g(z)\mapsto g(dz)$ and the basis of normalized Hecke eigenforms in each new subspace.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*,
  Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530
  ([doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277)), §1.7, p. 509, and §1.9, p. 510, for the normalization
  and the unique decomposition, here restricted to cusp forms.
- W. A. Stein, [*Modular Forms: A Computational Approach*](https://wstein.org/books/modform/stein-modform.pdf),
  Graduate Studies in Mathematics 79, AMS (2007), §9.2, (9.2.1), Theorem 9.4 and the paragraph on
  $S_k(N,\varepsilon)$ after its proof, pp. 161–162, for the direct sum at fixed character;
  Definition 9.9 and Proposition 9.10, p. 164, for normalization and eigenvalues.
