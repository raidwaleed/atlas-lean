# Difference sets, group rings and characters of finite abelian groups

Let $G$ be a finite abelian group with $v$ elements, written additively, let $D \subseteq G$ be a subset with $k$ elements, and let $\lambda \ge 0$ be an integer. Write the elements of the group ring $\mathbb{Z}[G]$ as sums $\sum_{g \in G} a_g [g]$ with integers $a_g$, where $[g][h] = [g + h]$, and put

$$\mathbf{D} = \sum_{d \in D} [d], \qquad \mathbf{D}^{-} = \sum_{d \in D} [-d], \qquad \mathbf{G} = \sum_{g \in G} [g].$$

A character of $G$ is a map $\psi \colon G \to \mathbb{C}$ with $\psi(0) = 1$ and $\psi(g + h) = \psi(g) \psi(h)$ for all $g, h \in G$; it is trivial if it has only the value $1$. Put $\psi(D) = \sum_{d \in D} \psi(d)$. The following three statements are equivalent.

1. $D$ is a [$(v, k, \lambda)$ difference set](../../additive-combinatorics/sidon-sets-difference-sets/difference-set-multiplier-conjecture/is-difference-set.md) in $G$, that is, for every $g \in G$ with $g \ne 0$ there are exactly $\lambda$ ordered pairs $(d, e)$ of elements of $D$ with $g = d - e$.
2. In $\mathbb{Z}[G]$ the equation $\mathbf{D} \, \mathbf{D}^{-} = (k - \lambda) [0] + \lambda \mathbf{G}$ holds.
3. $k^2 = k - \lambda + \lambda v$, and $|\psi(D)|^2 = k - \lambda$ for every character $\psi$ of $G$ that is not trivial.

## Expansion

The coefficient of $[g]$ in $\mathbf{D} \, \mathbf{D}^{-}$ is the number of the pairs $(d, e)$ of elements of $D$ with $g = d - e$; for $g = 0$ it is $k$. This gives the equivalence of the first two statements. Each character $\psi$ gives a ring homomorphism from $\mathbb{Z}[G]$ to $\mathbb{C}$ that maps $[g]$ to $\psi(g)$. It maps $\mathbf{D} \, \mathbf{D}^{-}$ to $\psi(D) \overline{\psi(D)} = |\psi(D)|^2$, because $\psi(-d)$ is the complex conjugate of $\psi(d)$. It maps $\mathbf{G}$ to $v$ if $\psi$ is trivial and to $0$ otherwise. So the third statement says that both sides of the equation in the second one have the same image under every character. By Fourier inversion on $G$ two elements of $\mathbb{Z}[G]$ with this property are equal. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Beth, Jungnickel and Lenz for the group ring equation of a difference set and for the values of the characters, compare the statement with it and give the place.

## Depends on

- [Difference set](../../additive-combinatorics/sidon-sets-difference-sets/difference-set-multiplier-conjecture/is-difference-set.md), for the first statement
- [Discrete Fourier transform on a finite abelian group](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-fun.md), for additive characters and the convention for $\psi(D)$

## Proof depends on

- [Fourier inversion on a finite abelian group](../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md), for the last step
- [Convolution theorem for one-dimensional characters](../../../GroupTheory/characters-of-finite-groups/convolution-on-finite-groups/char-pair-conv.md), for the value of a character at a product in the group ring

## Sources

- T. Beth, D. Jungnickel and H. Lenz, *Design Theory*, 2nd ed., Cambridge University Press, 1999 (not read; unverified).
- R. J. Turyn, *Character sums and difference sets*, Pacific Journal of Mathematics 15 (1965), 319–346 (not read; unverified).
