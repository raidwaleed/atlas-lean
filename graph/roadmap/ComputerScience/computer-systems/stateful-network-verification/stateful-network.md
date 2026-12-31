# Stateful networks of middleboxes

A *stateful network* connects hosts and finite-state middleboxes by directed packet channels. Middleboxes model firewalls, load balancers, caches and similar devices whose forwarding depends on the history of packets seen. A network consists of the following finite data.

- A finite set $P$ of *packets*: some of the tuples with a fixed number of fields, each field taking values in a fixed finite set.
- Finitely many *hosts*, each host $h$ with a set $P_h \subseteq P$ of packets it can send.
- Finitely many *middleboxes*. Each middlebox $m$ has a finite set $C_m$ of ports, a finite set $\Sigma[m]$ of states with an initial state $\sigma_I(m)$ and an error state, and a finite table of transitions
  $s \xrightarrow{(p, c)/(p_i, c_i)_{i = 1..k}} s'$ with $s, s' \in \Sigma[m]$, $p, p_i \in P$ and $c, c_i \in C_m$: in state $s$, on reading packet $p$ from port $c$, move to $s'$ and emit $p_1, \dots, p_k$, in this order, on the ports $c_1, \dots, c_k$. Here $k \ge 0$.
- A finite set of directed *channels*. A channel is an ordered pair of endpoints, its source and its destination, where an endpoint is a host or a port of a middlebox. The reverse of every channel is also a channel.

The table of a middlebox may have no transition, or several, for a given state, packet and port. The initial state may be the error state. Any pair of endpoints may be a channel, so a middlebox may be connected to itself, and two hosts may be connected directly; the source has no channel between two hosts.

## Sources

- Kalev Alpernas, Roman Manevich, Aurojit Panda, Mooly Sagiv, Scott Shenker, Sharon Shoham and Yaron Velner, "Abstract Interpretation of Stateful Networks", in *Static Analysis (SAS 2018)*, Lecture Notes in Computer Science 11002, Springer, 2018, pp. 86–106, <https://doi.org/10.1007/978-3-319-99725-4_8>; arXiv:1708.05904v3, <https://arxiv.org/abs/1708.05904v3>: Section 2 (the paragraph "Packets") and Section 3 ("Network Semantics": topology), in the numbering of the arXiv version.
