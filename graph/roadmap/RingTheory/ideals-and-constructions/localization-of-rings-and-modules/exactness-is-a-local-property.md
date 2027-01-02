# Exactness and bijectivity of linear maps over a commutative ring can be checked at its maximal ideals

Let $R$ be a commutative ring with identity, and let $f \colon M \to N$ and $g \colon N \to P$ be $R$-linear maps between $R$-modules. For a prime ideal $\mathfrak p$ of $R$ let $M_{\mathfrak p}$ be the [localization](../../../Algebra/modules/module-localization.md) of $M$ at $R \setminus \mathfrak p$, and let $f_{\mathfrak p} \colon M_{\mathfrak p} \to N_{\mathfrak p}$ be the $R_{\mathfrak p}$-linear map $m/s \mapsto f(m)/s$; likewise for $g$. The following conditions are equivalent:

1. $\operatorname{im} f = \ker g$;
2. $\operatorname{im} f_{\mathfrak p} = \ker g_{\mathfrak p}$ for every prime ideal $\mathfrak p$ of $R$;
3. $\operatorname{im} f_{\mathfrak m} = \ker g_{\mathfrak m}$ for every maximal ideal $\mathfrak m$ of $R$.

In particular, applying this to $0 \to M \to N$ and to $M \to N \to 0$, the map $f$ is injective, surjective or bijective if and only if $f_{\mathfrak m}$ has the same property for every maximal ideal $\mathfrak m$ of $R$, and if and only if $f_{\mathfrak p}$ has it for every prime ideal $\mathfrak p$ of $R$.

## Expansion

In $N_{\mathfrak p}$, the image of $f_{\mathfrak p}$ consists of the fractions $y/s$ with $y \in \operatorname{im} f$, and the kernel of $g_{\mathfrak p}$ of those with $y \in \ker g$, which gives the step from 1 to 2. For the step from 3 to 1, fix $x \in M$: the elements $r \in R$ with $r g(f(x)) = 0$ form an ideal that lies in no maximal ideal, so $g(f(x)) = 0$. For $y \in \ker g$ the elements $r$ with $ry \in \operatorname{im} f$ also form an ideal that lies in no maximal ideal, so $y \in \operatorname{im} f$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Atiyah and Macdonald's book for the local nature of injectivity, surjectivity and exactness, compare the statement with it and give the place.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Exactness of two consecutive linear maps](../../../Algebra/modules/exactness-of-two-linear-maps.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

- [Membership is detected at the maximal ideals](localization-of-ideals-and-submodules/mem-of-forall-mem-localized-at-maximal.md)
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md)
- [Every maximal ideal of a commutative ring is prime](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)

## Sources

- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969 (not read; unverified).
