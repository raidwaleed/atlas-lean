# Weak descending passage and survival

Let $X_1,X_2,\ldots$ be real-valued steps on a probability space, and let $S_0=0$ and
$S_n=X_1+\cdots+X_n$ be the walk with these steps. Starting at time one, let $\tau$ be the first
visit of the walk to $(-\infty,0]$, with $\tau=\infty$ if it never occurs:

$$
\tau=\inf\{n\ge1 : S_n\le0\},\qquad \inf\emptyset=\infty .
$$

For measurable steps
the event $\{\tau>n\}$ is measurable and
$\Pr(\tau>n)=\Pr(S_1>0,\ldots,S_n>0)$ for every integer $n\ge0$, including $\Pr(\tau>0)=1$. The steps
need not be independent or identically distributed.

The number $q_n=\Pr(\tau>n)$ is called the $n$-step survival probability of the walk.

## Sources

- Majumdar and Ziff, *Universal Record Statistics of Random Walks and Lévy Flights*, [discussion preceding (4), p. 2](https://www.lptms.universite-paris-saclay.fr/satya-majumdar/files/2010/12/MajumdarZiff08.pdf#page=2), for survival and first passage in a continuous symmetric walk. The present weak descending convention counts a return to zero as a hit and also allows steps with atoms.
