# External writes in UC

In universal composability (UC), a protocol is code for a probabilistic Turing
machine. The security experiment also has an environment, which supplies
inputs and produces the experiment's output bit, and an adversary, which
communicates with the protocol over the backdoor interface. The definition
below describes one external write in a run. It keeps the instances, the
contents of their tapes and the active instance, but not the computation of
the machines; a code may be an element of any fixed set.

Each copy of a machine in a run is an *instance*. Its **extended identity** is the
pair of its code and its identifier. The identifier of an instance is $0$ or a
pair $(p,s)$ of a party identifier $p$ and a session identifier $s$. Extended identities
distinguish instances uniquely.

A **configuration** of a run consists of:

- the finite list of the existing instances, in the order of their creation,
  given by their extended identities, which are pairwise different;
- the contents of the three communication tapes of each instance: input for
  calls, subroutine output for replies, and backdoor for traffic with the
  adversary. A tape holds a finite list of messages, oldest first, each with
  the extended identity of its sender if the sender disclosed it;
- the active instance and the initial instance, which are among the existing
  instances. Only one instance is active at a time.

An **external write** requests that a message be appended to one of the three
communication tapes of an instance. The sender is the active instance. It specifies in its request the message, the tape, the recipient, and whether
to disclose its extended identity. There are two ways to address the recipient:

- A **forced write** names the full extended identity.
- A **non-forced write** gives a predicate on extended identities.

A **control function** can change or forbid the request: from the extended
identity of the sender and the request it returns either a request or nothing.
If it returns nothing, the write is forbidden, and there is no next
configuration. Otherwise the request that it returns is carried out as follows.

- A forced write goes to the instance that it names. If it is absent, a new
  instance is created with that identity, running the specified code, as the
  latest instance and with empty tapes.
- For a non-forced write, among the existing instances that satisfy the
  predicate, the earliest created receives the message. If none qualifies, the
  write fails: no message is appended, and control returns to the initial
  instance.

The message, the tape and the disclosure are those of the request that the
control function returns. A successful write appends this message to this tape of
the recipient, together with the extended identity of the original sender if the
returned request discloses it, and passes control to the recipient.

## Remarks

The source's claims beyond the statement above.

In the intended runs only the environment has identifier $0$, the initial instance
is the environment, and the recipient of a write is another instance than the
sender. The definition asks for none of this: a write can reach its own sender,
and an instance other than the environment can have identifier $0$.

In the UC security experiment, protocol instances, including subroutines,
must give their own extended identities when sending, whereas the adversary must
hide its own.

## Sources

- Daniel Rausch, Ralf Küsters and Céline Chevalier, [*Embedding the UC Model into the IITM Model*](https://publ.sec.uni-stuttgart.de/rauschkuesterschevalier-eurocrypt-2022.pdf), EUROCRYPT 2022, §2.1, pp. 5 to 7 of the authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7, n. 5 on the adversary).
