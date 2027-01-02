# Steinitz's classification of finitely generated modules over a Dedekind domain

Let $R$ be a Dedekind domain with field of fractions $K$; a field is allowed. Let $M$ be a [finitely generated](../../finitely-generated-module.md) $R$-module, let $T$ be its [torsion submodule](../../../../Algebra/modules/torsion-submodule.md) and let $n = \dim_K (K \otimes_R M)$ be its rank.

1. $M \cong T \oplus M/T$, and $M/T$ is torsion-free of rank $n$.
2. If $n = 0$, then $M/T = 0$. If $n \ge 1$, then there is a nonzero ideal $I$ of $R$ with

    $$M/T \cong R^{n-1} \oplus I,$$

    and the class of $I$ in the ideal class group of $R$ is determined by $M$. It is called the Steinitz class of $M$.
3. There are $k \ge 0$, nonzero prime ideals $\mathfrak{p}_1, \dots, \mathfrak{p}_k$ of $R$, not necessarily distinct, and integers $e_1, \dots, e_k \ge 1$ with

    $$T \cong R/\mathfrak{p}_1^{e_1} \oplus \dots \oplus R/\mathfrak{p}_k^{e_k},$$

    and the pairs $(\mathfrak{p}_i, e_i)$ are determined by $M$ up to their order.
4. Two finitely generated $R$-modules are isomorphic if and only if they have the same rank, the same pairs $(\mathfrak{p}_i, e_i)$ up to order and, if the rank is at least $1$, the same Steinitz class.

## Expansion

The module $M/T$ is finitely generated and torsion-free, so it is projective, and $T$ is a direct summand of $M$. For $n \ge 1$ embed $M/T$ in $K^n$, and clear the denominators of the images of finitely many generators to get an embedding in $R^n$. Its image spans $K^n$ over $K$, so the projection to the last coordinate has a nonzero ideal as its image. This ideal is projective, so the projection splits, and by induction $M/T$ is a direct sum of $n$ nonzero ideals. For two nonzero ideals $I, J$ one has $I \oplus J \cong R \oplus IJ$: after a change of $I$ in its ideal class, $I + J = R$, and the map $(x, y) \mapsto x + y$ from $I \oplus J$ onto $R$ splits, with a kernel isomorphic to $I \cap J = IJ$. An isomorphism between $I_1 \oplus \dots \oplus I_n$ and $J_1 \oplus \dots \oplus J_n$ is given by an invertible matrix over $K$, and its determinant $d$ satisfies $d\, I_1 \cdots I_n = J_1 \cdots J_n$. This shows that the class is determined. The module $T$ is killed by a nonzero ideal, and it is the direct sum of its parts killed by powers of single primes. Each part is a module over a localization of $R$ at a nonzero prime, which is a principal ideal domain, and there the structure theorem applies. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Steinitz's articles and in the chapter of Bourbaki on divisors for the structure of finitely generated modules over a Dedekind domain, compare the statement with them and give the places.

## Depends on

- [Finitely generated module](../../finitely-generated-module.md)
- [Torsion submodule](../../../../Algebra/modules/torsion-submodule.md)
- [Similar ideals](../../../dedekind-domains/ideal-class-group/ideals-similar.md)

## Proof depends on

- [Finitely generated torsion-free modules over a Dedekind domain are projective](../../projective-of-is-dedekind-domain-of-is-t.md)
- [Ideal classes have representatives coprime to a given ideal](../../../dedekind-domains/ideal-class-group/exists-mk0-eq-and-is-coprime.md)
- [Unique factorisation of ideals in a Dedekind domain](../../../dedekind-domains/ideal-unique-factorization.md)
- [Structure theorem for finitely generated modules over a principal ideal domain, invariant factor form](../../../../Algebra/modules/structure-theorem-invariant-factor-form.md)
- [Uniqueness of the rank and the invariant factors over a principal ideal domain](../../../../Algebra/modules/uniqueness-of-invariant-factors.md)

## Sources

- E. Steinitz, Rechteckige Systeme und Moduln in algebraischen Zahlkörpern I, *Mathematische Annalen* 71 (1911), 328–354 (not read; unverified).
- N. Bourbaki, *Commutative Algebra, Chapters 1–7*, Springer, 1989 (not read; unverified).
