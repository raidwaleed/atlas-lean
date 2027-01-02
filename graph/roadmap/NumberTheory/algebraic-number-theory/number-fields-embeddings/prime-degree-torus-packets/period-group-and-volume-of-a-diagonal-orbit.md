# Period group and volume of the diagonal orbit of a lattice in a totally real field

Let $n = d + 1 \ge 2$, let $K$ be a totally real number field of degree $n$ with an ordered enumeration $\sigma_1, \dots, \sigma_n$ of its real embeddings, and let $M \subset K$ be a full lattice. The definitions are those of [the complete volume-weighted torus packet measure](complete-packet-measure.md): the space $X_n = \mathrm{SL}_n(\mathbb Z) \backslash \mathrm{SL}_n(\mathbb R)$, the unimodular lattice of $M$, the matrices $a(u) = \operatorname{diag}(e^{u_1}, \dots, e^{u_d}, e^{-(u_1 + \dots + u_d)})$ for $u \in \mathbb R^d$, the volume and the probability measure of an orbit, and the ring $\mathcal O_M = \{a \in K : aM \subseteq M\}$.

The map $\mathrm{SL}_n(\mathbb Z) g \mapsto \mathbb Z^n g$ identifies $X_n$ with the set of lattices of covolume $1$ in the space $\mathbb R^n$ of row vectors. The unimodular lattice of $M$ is then

$$
L_\sigma(M) = c\, \{(\sigma_1(m), \dots, \sigma_n(m)) : m \in M\},
$$

where $c > 0$ is the number for which the covolume is $1$. A real matrix $h$ with $|\det h| = 1$ acts by $L \mapsto L h$; if $\det h = 1$, this is right translation on $X_n$.

Put $L = L_\sigma(M)$, and let $\mathcal O_M^{\times,+}$ be the group of the units $\eta$ of $\mathcal O_M$ with $\sigma_j(\eta) > 0$ for every $j$.

1. For $u \in \mathbb R^d$, $L a(u) = L$ if and only if $a(u) = \operatorname{diag}(\sigma_1(\eta), \dots, \sigma_n(\eta))$ for some $\eta \in \mathcal O_M^{\times,+}$. So the period group $\Gamma_M = \{u \in \mathbb R^d : L a(u) = L\}$ is the image of the injective homomorphism $\mathcal O_M^{\times,+} \to \mathbb R^d$, $\eta \mapsto (\log \sigma_1(\eta), \dots, \log \sigma_d(\eta))$.
2. $\Gamma_M$ is a lattice of rank $d$ in $\mathbb R^d$. Hence the orbit $\{L a(u) : u \in \mathbb R^d\}$ is compact, and its volume, the covolume of $\Gamma_M$ in $\mathbb R^d$, is finite and positive.
3. For every diagonal matrix $\varepsilon$ with entries $\pm 1$ the lattice $L \varepsilon$ has the same period group $\Gamma_M$. So the volume of its orbit is that of the orbit of $L$, and it depends only on $K$, the ring $\mathcal O_M$ and the enumeration of the embeddings.
4. The probability measure of the orbit of $L \varepsilon$ is the image of the Haar probability measure of $\mathbb R^d / \Gamma_M$ under the injective map induced by $u \mapsto L \varepsilon a(u)$. It does not depend on the fundamental domain of $\Gamma_M$, nor on the point of the orbit that is used in place of $L \varepsilon$.

## Depends on

- [The complete volume-weighted torus packet measure](complete-packet-measure.md)
- [Reality at every embedding](../totally-real-fields/reality-at-every-embedding.md), for totally real fields.

## Proof depends on

- [Lattices with a given multiplier ring fall into finitely many classes](lattices-with-a-given-multiplier-ring.md): only that $\mathcal O_M$ has finite index in $\mathcal O_K$.
- [Dirichlet's unit theorem: the logarithmic image of the units is a full lattice](../../discriminants-ramification/units-of-number-fields/dirichlet-unit-theorem.md)

## Expansion

A good expansion separates the identification of the stabilizer of $L$ with totally positive units from the unit theorem for an order: the units of $\mathcal O_M$ have finite index in those of $\mathcal O_K$, and Dirichlet's unit theorem gives the rank.

## Sources

- ATLAS, [The complete volume-weighted torus packet measure](complete-packet-measure.md), for the definitions only. The main results are derived here.
- M. Einsiedler, E. Lindenstrauss, P. Michel and A. Venkatesh, *Distribution of periodic torus orbits on homogeneous spaces*, Duke Math. J. 148 (2009), 119–174 (not read; unverified), for periodic orbits of the diagonal group.
