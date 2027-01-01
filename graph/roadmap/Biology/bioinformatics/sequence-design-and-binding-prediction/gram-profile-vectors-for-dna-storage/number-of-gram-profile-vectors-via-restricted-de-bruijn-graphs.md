# Number of $\ell$-gram profile vectors via restricted de Bruijn graphs

An [$\ell$-gram profile](profile.md) counts the length-$\ell$ substrings of a
word over a finite alphabet. The [restricted profile](restricted-profile.md)
keeps the coordinates indexed by the allowed grams $S$. The
[profile classes](profile-class.md) group words that have the same restricted
profile; [counting classes and counting attainable profiles agree](card-profile-class.md).

The [nodes](nodes.md) and [arcs](arc.md) of the restricted de Bruijn graph
encode the overlap between successive grams. The [constraint matrix](constraint-matrix.md)
and [right-hand side](rhs.md) describe its [nonnegative](nonneg-solutions.md)
and [positive](pos-solutions.md) integer solution sets.

## Results

- **Closed profiles and integer solutions:** [Eulerian realization](pos-solutions-subset-closed-profiles.md)
  gives one inclusion, and [flow conservation for closed profiles](closed-profiles-subset-nonneg-solutions.md)
  gives the other.
- **Counting integer solutions:** the [Ehrhart quasipolynomial count](card-pos-solutions-nonneg-solutions-is-q.md)
  gives the degree and a common period bound in terms of the
  [cycle-length least common multiple](cycle-lcm.md).
- **Growth of the profile counts:** the [asymptotic order $\Theta'$](is-theta-prime.md)
  is treated for [closed words](card-closed-profiles-is-theta-prime.md) and
  [all words](card-profiles-is-theta-prime.md), for a
  [prescribed first node](card-profiles-from-is-theta-prime.md), a
  [prescribed last node](card-profiles-to-is-theta-prime.md), and
  [equal prescribed end nodes](card-profiles-from-to-self-is-theta-prim.md).
  The equal-endpoint result does not extend to arbitrary distinct endpoints
  under this definition of $\Theta'$; see [the end-node correction](https://github.com/facebookresearch/atlas-lean/issues/18276).
- **Unrestricted alphabet:** [growth when every $\ell$-gram is allowed](card-profiles-univ-is-theta-prime.md).

## Proof sketch

Argument given here; not taken from the source. The following is derived here, not stated in the source. Write $D(S)$ for the restricted graph, $V(S)$ for its vertices and $\mathcal E,\mathcal F$ for the positive and nonnegative solution sets, respectively. The source's end-node clause fails for distinct end nodes: for $S = \{01, 10\}$, with $\ell = 2$, $D(S)$ is a cycle of length $2$ and $|S| - |V(S)| = 0$, but words from $0$ to $1$ exist only when $n - \ell + 1$ is odd, so for every positive integer $\lambda$ the count vanishes at the large $n$ with $n - \ell + 1 = 2\lambda m$; the source's lower bound $|\mathcal E(n - p(z,z'); S)|$, with $p(z,z')$ the length of a shortest path from $z$ to $z'$, shifts $n$ by $p(z,z')$. For nonempty $S$ with strongly connected $D(S)$ and equal prescribed ends its argument applies with $p(z,z) = 0$, as every vector of $\mathcal E(n;S)$ is the profile of an Euler tour, which passes through every node; a prescribed first or last node lies between that case and all words. With $\lambda = 0$ the condition $\lambda \mid (n-\ell+1)$ would hold for no large $n$, so the lower bound in $\Theta'$ would be vacuous. For $S = \emptyset$, $D(S)$ is empty and vacuously strongly connected, but $|\mathcal E(n;S)| = |\mathcal F(n;S)| = 0$ for $n \ge \ell$, so the degree-$0$ claims would fail.

## Sources

- Han Mao Kiah, Gregory J. Puleo and Olgica Milenkovic, "Codes for DNA Sequence Profiles", [arXiv:1502.00517v1](https://arxiv.org/abs/1502.00517v1) (2015), Lemma 3.2, Theorem 3.3, Corollary 3.4 and Section 4. Conference version: *2015 IEEE International Symposium on Information Theory*, 814–818, <https://doi.org/10.1109/isit.2015.7282568>.
