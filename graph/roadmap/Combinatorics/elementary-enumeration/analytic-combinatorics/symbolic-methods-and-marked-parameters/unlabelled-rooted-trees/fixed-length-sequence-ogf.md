# Counting series of fixed-length sequences

Let $(X,w)$ be a combinatorial class with counting series $F(t)=\sum_{n\ge0}|X_n|\,t^n$ in $\mathbb Z[[t]]$, and let $k\ge0$ be an integer. The class $\operatorname{SEQ}_k(X)$ has as objects the ordered $k$-tuples $(x_1,\ldots,x_k)$ of objects of $X$, repetitions allowed, and gives such a tuple the size $w(x_1)+\cdots+w(x_k)$; for $k=0$ its only object is the empty tuple, of size $0$, and for $k=1$ the class is $X$ with its own size. It is the $k$-fold Cartesian product of $X$ with itself, where for $k\ge2$ the tuple $(x_1,\ldots,x_k)$ stands for the nested pair $((x_1,\ldots,x_{k-1}),x_k)$. Its counting series is

$$\sum_{n\ge0}|\operatorname{SEQ}_k(X)_n|\,t^n=F(t)^k .$$

Equivalently, for every $n\ge0$ the number of $k$-tuples of total size $n$ is $[t^n]F(t)^k$. For $k=0$ the series is the constant series $1$. No hypothesis on objects of size zero is made. Each size layer is still finite: the entries of a tuple of size $n$ have size at most $n$, and $X$ has finitely many objects of size at most $n$.

## Depends on

- [Cartesian product of combinatorial classes](../ordinary-symbolic-method/cartesian-product.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Proof depends on

- [Ordinary marked series of a Cartesian product](../marked-generating-functions/marked-cartesian-product.md)
- [Specialising a marked series to size counts](../marked-generating-functions/forgetting-marks.md)

## Informally uses

- [Ordinary generating function of a Cartesian product](../ordinary-symbolic-method/cartesian-product-ogf.md), whose derivation the source extends to any number of factors.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, neutral class, p. 24; §I.2.2, Theorem I.1, Cartesian product, p. 27](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.2, equation (27), p. 31](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, Theorem I.3 and its proof (sequence case), p. 84](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.1, "Sequence construction", p. 25 (the class $\mathrm{SEQ}(B)=\{\epsilon\}+B+(B\times B)+(B\times B\times B)+\cdots$, that is, the tuples $(\beta_1,\ldots,\beta_\ell)$ with $\ell\ge0$, the neutral structure being $\ell=0$) and p. 26 (the size $|\alpha|=|\beta_1|+\cdots+|\beta_\ell|$)](https://ac.cs.princeton.edu/home/AC.pdf); [§I.2.2, "Restricted constructions", p. 30, Eq. (26) and the display after it ($\mathrm{SEQ}_k(B):=B\times\cdots\times B\equiv B^k$), and p. 31, Eq. (27) ($A=\mathrm{SEQ}_k(B)\Rightarrow A(z)=B(z)^k$, since $\mathrm{SEQ}_k(B)$ stands for a product of $k$ factors)](https://ac.cs.princeton.edu/home/AC.pdf); [§I.2.2, Theorem I.1, proof, "Cartesian product", p. 28 (the derivation extends to an arbitrary number of factors) and "Sequence construction", p. 28 (the summands $1$, $B(z)$, $B(z)^2$, $\ldots$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
