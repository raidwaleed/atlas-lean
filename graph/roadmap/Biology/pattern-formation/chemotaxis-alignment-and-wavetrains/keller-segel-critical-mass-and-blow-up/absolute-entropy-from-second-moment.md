# Absolute entropy from signed entropy and the second moment

Let $u$ be a nonnegative density on the [plane](plane.md) $\mathbb R^2$ with finite
[mass](mass.md) $M=\int_{\mathbb R^2}u\,dx$, finite second moment $I=\int_{\mathbb R^2}|x|^2u\,dx$, where $|x|$ is the Euclidean norm, and finite signed entropy $\int_{\mathbb R^2}u\log u\,dx$; that is, $u$, $|x|^2u$ and $u\log u$ are Lebesgue integrable. Take $\log$ to be the natural logarithm and set $u\log u=u|\log u|=0$ where $u=0$. Then $u|\log u|$ is integrable and

$$
\int_{\mathbb R^2}u|\log u|\,dx\le\int_{\mathbb R^2}u\log u\,dx+I+2M\log(2\pi)+\frac{2}{e}.
$$

## Proof sketch

Since $u\ge0$, $u|\log u|=|u\log u|$ is integrable. Let $g(x)=\frac{1}{2\pi}e^{-|x|^2/2}$, which has integral $1$. The bound follows by integration from the pointwise inequality

$$
u|\log u|\le u\log u+|x|^2u+2\log(2\pi)\,u+\frac{2}{e}\,g.
$$

Where $u\ge1$ or $u=0$, it holds since the last three terms are nonnegative. Where $0<u<1$, put $s=u/g$. Then $-s\log s\le 1/e$, and $\log s=\log u+|x|^2/2+\log(2\pi)$; multiplying by $2g$ gives the inequality.

## Sources

- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", Electronic Journal of Differential Equations 2006(44) (2006), 1–33, Lemma 2.6, p. 9. https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf (not read; unverified).
