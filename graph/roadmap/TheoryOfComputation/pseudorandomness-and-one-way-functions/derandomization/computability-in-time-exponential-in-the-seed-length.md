# Computability in time exponential in the seed length

Let $\ell : \mathbb{N} \to \mathbb{N}$, and for every $n \in \mathbb{N}$ let $G_n : \{0,1\}^{\ell(n)} \to \{0,1\}^{n}$ be a function. The family $(G_n)$ is *computable in time $2^{O(\ell(n))}$* if there are a constant $c \in \mathbb{N}$ and a deterministic multi-tape Turing machine with the binary alphabet and finitely many states that halts on every input and that, for every $n$ and every $z \in \{0,1\}^{\ell(n)}$, started on the [bit string that encodes](../../complexity-classes/the-classes-p-np-and-conp/bit-encode.md) the pair $(n, z)$, with $n$ in binary, outputs the bits of $G_n(z)$ within $c \cdot 2^{c\,\ell(n)} + c$ steps.

See also [Pseudorandom generators against circuits](pseudorandom-generators-against-circuits.md).

## Sources

- S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3), 2012, <https://people.seas.harvard.edu/~salil/pseudorandomness/>
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009
