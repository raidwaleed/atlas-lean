# Siegel's operator and cusp forms for the full Siegel modular group

For $g \ge 1$ let $\mathfrak{H}_g$ be the Siegel upper half-space, the set of symmetric complex $g \times g$ matrices $Z$ with positive definite imaginary part. The group $\operatorname{Sp}_{2g}(\mathbb{Z})$ acts on it by $\gamma Z = (AZ + B)(CZ + D)^{-1}$ for $\gamma = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ with $g \times g$ blocks. Let $k$ be an integer. A Siegel modular form of degree $g$ and weight $k$ is a holomorphic function $f \colon \mathfrak{H}_g \to \mathbb{C}$ with $f(\gamma Z) = \det(CZ + D)^k f(Z)$ for all $\gamma \in \operatorname{Sp}_{2g}(\mathbb{Z})$ that is bounded on $\{Z : \operatorname{Im} Z - \varepsilon 1_g \text{ positive semidefinite}\}$ for every $\varepsilon > 0$. Such a form has a unique Fourier expansion

$$
f(Z) = \sum_{T} a(T)\, e^{2 \pi i \operatorname{tr}(TZ)} ,
$$

where $T$ runs over the positive semidefinite symmetric $g \times g$ matrices with integral diagonal entries and with $2T$ integral. The form $f$ is a cusp form if $a(T) = 0$ for every $T$ that is not positive definite. A Siegel modular form of degree $0$ is a complex number.

Let $f$ be a Siegel modular form of degree $g$ and weight $k$. For $Z' \in \mathfrak{H}_{g-1}$ the limit

$$
(\Phi f)(Z') = \lim_{\lambda \to \infty} f \begin{pmatrix} Z' & 0 \\ 0 & i \lambda \end{pmatrix}
$$

exists; for $g = 1$ this means the limit of $f(i\lambda)$. The function $\Phi f$ is a Siegel modular form of degree $g - 1$ and weight $k$, and $\Phi f = 0$ if and only if $f$ is a cusp form.

## Expansion

The Fourier series converges uniformly on the set where $\operatorname{Im} Z - \varepsilon 1_g$ is positive semidefinite, so the limit can be taken term by term. Only the $T$ whose last diagonal entry is $0$ remain; as $T$ is positive semidefinite, its last row and column are then $0$. The transformation rule of $\Phi f$ comes from an embedding of $\operatorname{Sp}_{2g-2}(\mathbb{Z})$ into $\operatorname{Sp}_{2g}(\mathbb{Z})$. For the kernel, the transformation rule for block diagonal matrices gives $a(T) = \pm a(U^{\mathsf{T}} T U)$ for $U \in \operatorname{GL}_g(\mathbb{Z})$. If $T$ is not positive definite, there is a $U$ for which the last row and column of $U^{\mathsf{T}} T U$ are $0$, because the kernel of $T$ contains an integral vector with coprime entries. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Klingen's book for Siegel's operator and the definition of cusp forms, compare the statement with it, the condition of boundedness included, and give the place.

## Depends on

- [The Siegel upper half space](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The integral symplectic group](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/sp.md)
- [The action of the symplectic group on the Siegel upper half space](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/smul-properties-of-mem-sp.md)

## Proof depends on

None.

## Sources

- H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge Studies in Advanced Mathematics 20, Cambridge University Press, 1990 (not read; unverified).
- E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254, Springer, 1983 (not read; unverified).
