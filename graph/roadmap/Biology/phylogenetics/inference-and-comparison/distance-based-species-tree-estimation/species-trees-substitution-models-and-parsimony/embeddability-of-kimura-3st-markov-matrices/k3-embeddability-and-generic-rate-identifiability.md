# Embeddability and rate identifiability of Kimura 3ST Markov matrices

**Setting.** For real $a,b,c,d$ the *Kimura 3ST* (K3) matrix is

$$K(a,b,c,d)=\begin{pmatrix}a&b&c&d\\ b&a&d&c\\ c&d&a&b\\ d&c&b&a\end{pmatrix}.$$

It is Markov when $a,b,c,d\ge0$ and $a+b+c+d=1$. Put

$$x=a+b-c-d,\qquad y=a-b+c-d,\qquad z=a-b-c+d .$$

Let $S$ be the matrix with rows $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$, and for a K3 Markov matrix $K(a,b,c,d)$ with $x,y,z>0$ let $\operatorname{Log}K(a,b,c,d)=S\,\mathrm{diag}(0,\log x,\log y,\log z)\,S^{-1}$. For real $x,y,z$ let $M(x,y,z)$ be the K3 matrix with

$$a=\tfrac14(1+x+y+z),\quad b=\tfrac14(1+x-y-z),\quad c=\tfrac14(1-x+y-z),\quad d=\tfrac14(1-x-y+z).$$

A real matrix $M$ is *embeddable* if $M=e^Q$ for some [rate matrix](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) $Q$. It is *K3-embeddable*, *K2-embeddable* or *JC-embeddable* if $Q$ can be taken to be a rate matrix of the form $K(\alpha,\beta,\gamma,\delta)$, with moreover $\gamma=\delta$ in the second case and $\beta=\gamma=\delta$ in the third. The rates of $M$ are *identifiable* if there is exactly one rate matrix $Q$ with $e^Q=M$. Volumes, areas and lengths are Lebesgue measures.

**Theorem.** Let $M=K(a,b,c,d)$ be a K3 Markov matrix, with $x,y,z$ as above.

1. $M=e^Q$ for some real matrix $Q$ of the form $K(\alpha,\beta,\gamma,\delta)$ if and only if $x,y,z>0$, and then the only such $Q$ is $\operatorname{Log}M$.
2. $M$ is K3-embeddable if and only if $x,y,z>0$ and

$$x\ge yz,\qquad y\ge xz,\qquad z\ge xy .$$

3. If $x,y,z$ are pairwise distinct, then every real matrix $Q$ with $e^Q=M$ is $\operatorname{Log}M$; in particular, $x,y,z>0$ if there is such a $Q$. Still for pairwise distinct $x,y,z$, $M$ is embeddable if and only if it is K3-embeddable, hence if and only if the conditions of item 2 hold, and if it is embeddable, its rates are identifiable.

Moreover:

4. *(Genericity.)*
   - The set of $(x,y,z)$ for which $M(x,y,z)$ is embeddable and either is not K3-embeddable or does not have identifiable rates has volume $0$.
   - For the Kimura 2ST matrices $M(x,y,y)$, the set of $(x,y)$ for which $M(x,y,y)$ is embeddable but not K2-embeddable has positive area, and so has the set for which it is embeddable without identifiable rates. For $2\pi\le\lambda\le2\mu$, the matrix $M(e^{-\lambda},-e^{-\mu},-e^{-\mu})$ is embeddable, is $e^{Q_1}=e^{Q_2}$ for two different rate matrices, and is not K2-embeddable.
   - For the Jukes–Cantor matrices $M(t,t,t)$, every embeddable one is JC-embeddable, and the set of $t$ for which $M(t,t,t)$ is embeddable without identifiable rates has positive length. For $\lambda\ge4\pi$, the matrix $M(e^{-\lambda},e^{-\lambda},e^{-\lambda})$ is $e^{Q_1}=e^{Q_2}$ for two different rate matrices.
5. *(Volumes.)* The set of $(x,y,z)$ for which $M(x,y,z)$ is Markov has volume $8/3$. Its part with $a\ge b$, $a\ge c$ and $a\ge d$ has volume $2/3$, its part with $x,y,z>0$ has volume $1/2$, and its part with $a\ge b+c+d$ has volume $1/3$. The set for which $M(x,y,z)$ is embeddable has volume $1/4$, which is $3/32$ of $8/3$.

See [Volume of the diagonally dominant embeddable Kimura 3ST matrices](volume-of-the-diagonally-dominant-embeddable-kimura-3st-matrices.md) for the embeddable matrices with $a\ge b+c+d$.

## Remarks

- The matrix $S$ is a Hadamard matrix, and it diagonalizes every K3 matrix: $K(a,b,c,d)=S\,\mathrm{diag}(a+b+c+d,x,y,z)\,S^{-1}$. So the eigenvalues of $M(x,y,z)$ are $1,x,y,z$, and those of a K3 Markov matrix are $1$ and the numbers $x,y,z$ defined above.
- The set in item 5 on which $M(x,y,z)$ is Markov is the tetrahedron with vertices $(1,1,1)$, $(1,-1,-1)$, $(-1,1,-1)$, $(-1,-1,1)$. These points correspond to the four matrices with one of $a,b,c,d$ equal to $1$.
- The embeddable matrices make up $3/32$, about $9.4\%$, of the K3 Markov matrices in this volume.
- If $x,y,z>0$, then $\operatorname{Log}M$ is the principal logarithm of the K3 Markov matrix $M$.
- Example 3.6 of the second source below is one of the matrices $M(e^{-\lambda},-e^{-\mu},-e^{-\mu})$ with $2\pi\le\lambda\le2\mu$ of item 4.

These remarks are not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

If $Q$ is a logarithm of $M$, eigenvectors of $Q$ are eigenvectors of $M$ with eigenvalues exponentiated; with distinct eigenvalues the eigenvectors are the columns of $S$, so any real logarithm is simultaneously diagonalized by $S$, has K3 form, and real eigenvalues force the principal branch. Writing $\operatorname{Log}M=K(\alpha,\beta,\gamma,\delta)$, the off-diagonal entries are $\tfrac14(\log x-\log y-\log z)$-type combinations, e.g. $\beta=\tfrac14\log(x/(yz))$, so nonnegativity of the rates is exactly $x\ge yz$, $y\ge xz$, $z\ge xy$. Repeated eigenvalues form a measure-zero set in the 3ST tetrahedron but are forced by the 2ST and JC constraints, where non-principal complex branches $\log\lambda+2\pi ik$ can produce additional real Markov generators. The volumes in item 5 are elementary integrals over the regions cut out by the inequalities there and in item 2.

(derived here from the prerequisites; not the source's proof)

If $Q$ is a real matrix with $e^Q=M$, then $Q$ commutes with $M$. When $1,x,y,z$ are pairwise distinct, the columns of $S$ are therefore eigenvectors of $Q$, its eigenvalues are real, and they are $0,\log x,\log y,\log z$. (For a Markov matrix, $x=1$ forces $c=d=0$ and $y=z$, and likewise for $y$ and $z$, so it is enough that $x,y,z$ are pairwise distinct.) Writing $\operatorname{Log}M=K(\alpha,\beta,\gamma,\delta)$ gives

$$
\beta=\tfrac14\log\frac{x}{yz},\qquad \gamma=\tfrac14\log\frac{y}{xz},\qquad \delta=\tfrac14\log\frac{z}{xy},
$$

so the rates are nonnegative exactly under the inequalities of item 2. The points $(x,y,z)$ with two equal coordinates have volume $0$, but the 2ST and Jukes–Cantor matrices consist of such points, and there a pair of complex conjugate logarithms of a repeated eigenvalue can give further real rate matrices.

## Sources

- Jordi Roca-Lacostena, Jesús Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", Journal of Theoretical Biology 445 (2018), 128–135, <https://doi.org/10.1016/j.jtbi.2018.02.005>. Published version of arXiv:1703.02263, cited next; locators there refer to the arXiv version.
- J. Roca-Lacostena, J. Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", arXiv:1703.02263 (2017), Lemma 2.4, Theorem 3.3, Lemma 3.4, Corollary 3.5, Example 3.6, Theorem 3.9 and Theorem 4.1. <https://doi.org/10.48550/arXiv.1703.02263>
