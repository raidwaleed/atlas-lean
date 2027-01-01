# Cosine gap for rational rotations

Let $p\ge 0$ and $q\ge 2$ be coprime integers and put $\theta=p\pi/q$. For every integer $m\ge 0$,

$$
\begin{aligned}
q\mid m &\implies |\cos(m\theta)|=1,\\
q\nmid m &\implies |\cos(m\theta)|\le \cos(\pi/q).
\end{aligned}
$$

In the second case equality holds exactly when $mp\equiv 1$ or $mp\equiv-1\pmod q$. The two residue classes coincide for $q=2$.

## Proof sketch

Let $r$ be the residue of $mp$ modulo $q$, with $0\le r < q$. Then $m\theta$ and $r\pi/q$ differ by an integer multiple of $\pi$, so $|\cos(m\theta)|=|\cos(r\pi/q)|$. Since $p$ and $q$ are coprime, $r=0$ exactly when $q\mid m$, and then the value is $1$.

Let $r\ne 0$ and let $d=\min(r,q-r)$ be the distance from $r$ to the nearer endpoint of $[0,q]$. Then $1\le d\le q/2$. Since $\cos(\pi-t)=-\cos t$ and $0\le d\pi/q\le\pi/2$, we get $|\cos(r\pi/q)|=\cos(d\pi/q)$. The cosine is strictly decreasing on $[0,\pi]$, so $\cos(d\pi/q)\le\cos(\pi/q)$, with equality exactly when $d=1$, that is, when $r=1$ or $r=q-1$.

## Sources

Derived here.
