# Brauer group of a smooth curve over an algebraically closed field

Let $k$ be an algebraically closed field of any characteristic. Let $X$ be a smooth curve over $k$, that is, a connected smooth scheme of finite type and of dimension $1$ over $k$; it need not be proper. Then its [cohomological Brauer group](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md) is zero:

$$
\operatorname{Br}(X) = H^2_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m) = 0.
$$

## Expansion

The scheme $X$ is Noetherian and integral, and its local rings are regular. So $\operatorname{Br}(X)$ is contained in the Brauer group of its function field $K$, and it is enough to show that this group is zero. The field $K$ has transcendence degree $1$ over $k$. Let $D$ be a division algebra of finite dimension $n^2$ over $K$ with centre $K$. Its reduced norm is given in a basis of $D$ by a homogeneous polynomial of degree $n$ in $n^2$ variables over $K$, and it is zero only at the origin, because every nonzero element of $D$ is invertible. By Tsen's theorem this is possible only for $n^2 \le n$, that is, for $n = 1$. So every central simple algebra over $K$ is a matrix algebra over $K$, and $\operatorname{Br}(K) = 0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Grothendieck's article and in the book of Colliot-Thélène and Skorobogatov for the Brauer group of a smooth curve over an algebraically closed field, compare the statement with them and give the places.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](../../../NumberTheory/arithmetic-geometry/local-to-global-principles-and-obstructions/hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)

## Proof depends on

- [Restriction of Brauer classes on a regular integral Noetherian scheme to its function field](restriction-to-the-function-field.md)
- [Stalks of smooth schemes over a regular ring are regular](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
- [Tsen's theorem in transcendence degree one](../../../FieldTheory/extensions-and-closure/tsen-s-theorem/exists-ne-zero-eval-eq-zero-of-trdeg-eq.md)

## Sources

- A. Grothendieck, *Le groupe de Brauer III: Exemples et compléments*, in *Dix exposés sur la cohomologie des schémas*, North-Holland, 1968 (not read; unverified).
- J.-L. Colliot-Thélène and A. N. Skorobogatov, *The Brauer–Grothendieck Group*, Ergebnisse der Mathematik und ihrer Grenzgebiete 71, Springer, 2021 (not read; unverified).
