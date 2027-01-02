# Presentation of frames by generators and relations

A *frame* is a complete lattice in which $a \wedge \bigvee_i b_i = \bigvee_i (a \wedge b_i)$ for every element $a$ and every family $(b_i)$; a *frame homomorphism* is a map between frames that preserves all joins and all finite meets, the greatest element as the empty meet included.

Let $G$ be a set. Here an *expression* over $G$ is a set $E$ of finite subsets of $G$. For a frame $L$ and a map $f \colon G \to L$ its value is

$$
f[E] = \bigvee_{A \in E} \ \bigwedge_{g \in A} f(g),
$$

where the meet over $A = \varnothing$ is the greatest element and the join over $E = \varnothing$ is the least element of $L$. Let $R$ be a set of pairs of expressions over $G$.

Then there are a frame $F$ and a map $\eta \colon G \to F$ with $\eta[E] = \eta[E']$ for all $(E, E') \in R$ and with the following property: for every frame $L$ and every map $f \colon G \to L$ with $f[E] = f[E']$ for all $(E, E') \in R$ there is exactly one frame homomorphism $h \colon F \to L$ with $h \circ \eta = f$.

## Expansion

First let $R$ be empty. Let $D$ be the set of all sets $U$ of finite subsets of $G$ such that $A \in U$ and $A \subseteq B$ imply $B \in U$ for every finite $B \subseteq G$. Ordered by inclusion it is a frame, with unions as joins and intersections as meets. Put $\eta_0(g) = \{A : g \in A\}$. For a map $f$ to a frame $L$ let $h_0(U) = f[U]$; this is the only frame homomorphism $D \to L$ with $h_0 \circ \eta_0 = f$.

For general $R$ and an expression $E$ let $\hat E = \eta_0[E]$, the set of all finite subsets of $G$ that contain a member of $E$. Let $F$ be the set of all $U \in D$ such that for all $V \in D$ and all $(E, E') \in R$ one has $V \cap \hat E \subseteq U$ if and only if $V \cap \hat E' \subseteq U$. This is a sublocale of $D$: it is closed under all intersections, and with $U$ it contains the largest $W' \in D$ with $W' \cap W \subseteq U$, for every $W \in D$. Let $j(U)$ be the least element of $F$ that contains $U$. Then $j$ preserves finite intersections: for $T \in F$ and $U, V \in D$ with $U \cap V \subseteq T$ the set $j(U)$ lies in the largest $W' \in D$ with $W' \cap V \subseteq T$, which is in $F$, so $j(U) \cap V \subseteq T$, and in the same way $j(U) \cap j(V) \subseteq T$; take $T = j(U \cap V)$. So $F$ is a frame in which the join of a family is $j$ of its union, and $j \colon D \to F$ is a surjective frame homomorphism with $j(\hat E) = j(\hat E')$ for $(E, E') \in R$. Put $\eta = j \circ \eta_0$. If $f$ satisfies the relations, then for every $x \in L$ the largest $U \in D$ with $h_0(U) \le x$ lies in $F$. It follows that $h_0(j(U)) = h_0(U)$ for every $U \in D$, and the restriction of $h_0$ to $F$ is the required homomorphism. It is unique, as $h \circ j$ must be $h_0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Johnstone's book for the construction of a frame from generators and relations, compare the statement with it, in particular the form of the relations, and give the place.

## Depends on

- [Locales as the opposite of frames](../../../../Topology/categorical-topology/locales-and-the-frame-of-open-sets/locales-as-the-opposite-of-frames.md), for frames and frame homomorphisms
- [Complete lattice](../../complete-lattices-and-infinite-joins/complete-lattice.md), for joins and meets
- [Up-set (upward closed subset) of a partially ordered set: a subset U such that x ∈ U and x ≤ y imply y ∈ U](../../../ordered-sets/up-set.md), for the members of $D$ in the inclusion order on finite subsets of $G$

## Proof depends on

- [Closure under meets and Heyting implications](../../../../Topology/categorical-topology/sublocales-of-a-frame/closure-under-meets-and-heyting-implications.md), for the definition of a sublocale, which $F$ satisfies

## Sources

- P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics 3, Cambridge University Press, 1982 (not read; unverified).
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Birkhäuser, 2012 (not read; unverified).
