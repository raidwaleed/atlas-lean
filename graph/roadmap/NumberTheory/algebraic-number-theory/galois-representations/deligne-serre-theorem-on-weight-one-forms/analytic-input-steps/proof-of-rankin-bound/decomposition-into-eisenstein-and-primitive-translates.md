# Decomposition into Eisenstein series and translates of primitive cusp forms

**Theorem (Deligne–Serre, §1.9, p. 510).** Let $N \ge 1$ and $k \ge 1$ be integers, and let $\varepsilon$ be a Dirichlet character modulo $N$ with $\varepsilon(-1)=(-1)^k$. For each positive divisor $M$ of $N$ through which $\varepsilon$ factors under reduction on units, write $\varepsilon_M$ for the resulting character modulo $M$.

Every modular form $f$ of type $(k,\varepsilon)$ on $\Gamma_0(N)$ has a unique decomposition, for $z$ in the upper half-plane,

$$
f(z)=E(z)+\sum_{(M,g,d)} c_{M,g,d}\,g(dz).
$$

Here $E$ belongs to the Eisenstein subspace of weight $k$, level $N$, and character $\varepsilon$: the complement of the cusp forms in the space of modular forms of type $(k,\varepsilon)$ that is spanned by Eisenstein series, whose coefficients the page on the [decomposition into cusp forms and Eisenstein series](../../eisenstein-basis.md) lists. The two subspaces meet only in zero (Stein, 2007, §5.1, p. 83). The triples consist of an eligible divisor $M$ as above, a primitive cusp form $g$ of type $(k,\varepsilon_M)$ on $\Gamma_0(M)$, and a positive divisor $d$ of $N/M$. Each $g$ is normalized to have first Fourier coefficient $1$, as in §1.7. The coefficients $c_{M,g,d}$ are complex and only finitely many are nonzero. Uniqueness means that $f$ determines both $E$ and the coefficient of each distinct triple.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md)
- [Primitive forms of type (k, ε) on Γ₀(N)](primitive-forms-of-type-k-epsilon.md)
- [Raising the level by $z \mapsto dz$](level-raise.md)
- [Decomposition into cusp forms and coefficient sequences of Eisenstein type](../../eisenstein-basis.md), for the Eisenstein subspace

## Proof depends on

- [Decomposition into cusp forms and coefficient sequences of Eisenstein type](../../eisenstein-basis.md), for the direct sum with the cusp forms
- [Primitive forms of type (k, ε) on Γ₀(N)](primitive-forms-of-type-k-epsilon.md), for the old and the new forms

## Expansion

The direct sum with the cusp forms splits $f$ into $E$ and a cusp form, and both are determined by $f$. For the cusp form the decomposition is the theorem of Atkin, Lehner and Li (Stein, 2007, §9.2, Theorem 9.4 and the remark after it, p. 162). Two steps of it are missing here.

- Spanning. The cusp forms of type $(k,\varepsilon)$ are the orthogonal sum of the old and the new forms, and the old forms are spanned by the $g(dz)$ with $g$ of a smaller level. By induction on $N$ it is enough that the new forms of each level are spanned by primitive forms. State that the adjoint of $T_p$, $p\nmid N$, for the Petersson inner product is $\overline{\varepsilon(p)}\,T_p$, so that the new forms have a basis of common eigenvectors, and that a nonzero new form which is an eigenvector of all these $T_p$ has a nonzero first coefficient.
- Independence. State that two different primitive forms of levels dividing $N$ have different eigenvalues at some prime $p\nmid N$ (multiplicity one). A linear relation then holds for each primitive form $g$ separately, and the $g(dz)$ for one $g$ are independent, because their expansions begin at different powers $q^d$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.9, p. 510 (decomposition and uniqueness); §1.7, p. 509 (normalization of primitive forms).
- W. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79, AMS (2007), §5.1, p. 83 (the Eisenstein subspace and the direct sum with the cusp forms); §9.2, Theorem 9.4 and the remark after it on $S_k(N, \varepsilon)$, p. 162 (the decomposition of the cusp forms).
