# Unit costs for two-list graph access

Fix nonnegative integers $n$ and $w$. A vertex index is an integer $i$ with $0\le i < n$;
a word is a string of $w$ bits. In the word-RAM convention for these lists, the cost of each
of the following accesses is one unit:

- read at a word address, or write a word at a word address;
- compare two words;
- read the flag at a vertex index, or write a Boolean value to that flag;
- fetch the list reference at a vertex index, with a Boolean direction selector
  (true for incoming, false for outgoing).

A fetch denotes obtaining the reference, not scanning the entries. The charge is defined on
operations without requiring a particular layout. At $n=0$ there is no index for a flag access
or fetch; at $w=0$ the empty string is the sole word.

See [Incoming and outgoing lists for graph searches](incoming-and-outgoing-lists.md) for the representation
and [Word layout of incoming and outgoing lists](two-list-word-layout.md) for the references and flags.
For the underlying machine model see [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md).

## Sources

- P. Morin, *Open Data Structures: An Introduction*, Athabasca University Press, 2013, §1.4, pp. 18–19 (word operations), §12.2, pp. 252–255 (list access), and §12.3.1, pp. 256–257 (flags and scanning).
