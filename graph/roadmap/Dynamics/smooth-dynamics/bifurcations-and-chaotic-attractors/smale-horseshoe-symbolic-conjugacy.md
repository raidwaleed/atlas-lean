# Topological conjugacy of the Smale horseshoe to the two-shift

Let $F$ be an [affine Smale horseshoe map](smale-horseshoe-map.md) on $S = [0, 1]^2$ with expansion $\lambda > 2$, contraction $0 < \mu < 1/2$, horizontal intervals $I_0, I_1$ and vertical intervals $J_0, J_1$, and let $\Lambda = \bigcap_{n \in \mathbb{Z}} F^n(S)$ be its [maximal invariant set](maximal-invariant-set.md). Then:

1. $F$ is a homeomorphism of the plane for which $\Lambda$ is a [hyperbolic invariant set](../shadowing-lemma/is-hyperbolic.md);
2. $\Lambda$ is a Cantor set: it is compact, nonempty, perfect (no point of $\Lambda$ is isolated in $\Lambda$) and totally disconnected;
3. $\Lambda$ is $F$-invariant: $F(\Lambda) = \Lambda$;
4. $F|_\Lambda$ is topologically conjugate to the two-sided [full shift](../../topological-symbolic-dynamics/full-shift-and-cellular-automata/full-shift-space.md) on two symbols: there is a homeomorphism $e : \Lambda \to \{0, 1\}^{\mathbb{Z}}$, for the product topology, with $e(F(x)) = \sigma(e(x))$ whenever $x \in \Lambda$ and $F(x) \in \Lambda$, hence for every $x \in \Lambda$ by invariance, where $\sigma$ is the [unit shift](../../topological-symbolic-dynamics/full-shift-and-cellular-automata/unit-shift.md), $(\sigma(s))_n = s_{n+1}$.

## Proof sketch

Put $H_i=[0,1]\times I_i$ and $\Sigma_2=\{0,1\}^{\mathbb Z}$. For each symbol sequence $s \in \Sigma_2$ and $N \ge 0$, the finite cylinder intersection $\bigcap_{k=-N}^{N} F^{-k}(H_{s_k})$ is a nonempty closed rectangle of horizontal width $\mu^{N}$ and vertical height $\lambda^{-(N+1)}$ by induction on the affine stretching along horizontal and vertical strips. As $N \to \infty$, the diameters shrink geometrically to $0$ because $\mu < 1/2$ and $\lambda^{-1} < 1/2$, so Cantor's intersection theorem gives a unique point $e^{-1}(s) \in \Lambda$, where $e$ records the itinerary and hence intertwines $F$ and $\sigma$. Continuity of $e$ and $e^{-1}$ follows from disjointness of $H_0$ and $H_1$ and compactness of $\Lambda$ and $\Sigma_2$. The homeomorphism also gives the Cantor-set assertion.

## Remarks

The source's claims beyond the statement above. The coding by the two-shift, as Smale and Shub describe it for the horseshoe on the disc (opening section), makes the periodic points dense in $\Lambda$ and gives $F^n$ exactly $2^n$ fixed points in $\Lambda$ for every $n \ge 1$. These are points, not orbits of least period $n$: for $n = 2$ there is just one orbit of least period two. Topological entropy is an invariant of conjugacy, and that of the full shift on $r$ symbols is $\log r$ because the shift has $r^N$ blocks of length $N$ (Marcus and Williams, section "Invariants of conjugacy and variants of the conjugacy problem"), so $F|_\Lambda$ has entropy $\log 2$.

For the horseshoe on the disc, Smale and Shub make the coding explicit (opening section). Write $f$ for their map, $B$ and $D$ for its two rectangles and $\Lambda_f$ for its invariant set. For every sequence $a \in \{0, 1\}^{\mathbb{Z}}$ there is exactly one point $h(a) \in \Lambda_f$ such that, for all $n \in \mathbb{Z}$, $f^n(h(a))$ lies in $B$ if $a_n = 1$ and in $D$ if $a_n = 0$. The map $h$ is a homeomorphism from $\{0, 1\}^{\mathbb{Z}}$ onto $\Lambda_f$ and satisfies $f \circ h = h \circ \sigma$, so every dynamical property of the shift holds equally for $f$ on $\Lambda_f$.

## Sources

- S. Smale, ["Differentiable dynamical systems"](https://doi.org/10.1090/S0002-9904-1967-11798-1), *Bulletin of the American Mathematical Society* 73 (1967), no. 6, 747–817, Section I.5.
- A. Katok and B. Hasselblatt, [*Introduction to the Modern Theory of Dynamical Systems*](https://doi.org/10.1017/CBO9780511809187), Cambridge University Press, 1995, Proposition 2.5.1 and Theorem 2.5.2.
- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Theorem 5.1.1 and Theorem 5.2.2.
- S. Smale and M. Shub, "Smale horseshoe", *Scholarpedia* 2(11):3012 (2007), doi:10.4249/scholarpedia.3012, revision 91781, <http://www.scholarpedia.org/w/index.php?title=Smale_horseshoe&oldid=91781>: the opening section, on the coding of the horseshoe by the two-shift and the properties it transfers.
- B. Marcus and S. Williams, "Symbolic dynamics", *Scholarpedia* 3(11):2923 (2008), doi:10.4249/scholarpedia.2923, revision 143845, <http://www.scholarpedia.org/w/index.php?title=Symbolic_dynamics&oldid=143845>: section "Invariants of conjugacy and variants of the conjugacy problem", on topological entropy.
