# Finite exactness for commuting chains with a unique periodic ground state

**Theorem.** Let the positive-semidefinite local interaction h be translation invariant on nearest-neighbor sites of a finite-dimensional spin chain, and suppose its translates commute. Assume that on every sufficiently large periodic ring the chain is frustration free and has a unique ground vector. If the ring Hamiltonian has a positive eigenvalue, then the eventual periodic gap exists and some finite level of Rai et al.'s LTI hierarchy attains it. The argument allows entangled ground states. The general noncommuting injective-MPS question remains open.

## Reduction to a finite weighted directed graph

The interaction algebras of the left and right bonds on a shared site commute, by expanding the terms against linearly independent operator bases on the exterior sites. The finite-dimensional commuting-algebra decomposition used by Bravyi and Vyalyi then splits a site as a direct sum of sectors
`H = ⊕_a H_a^L ⊗ H_a^R`, with the incoming algebra supported on the left factor and the outgoing algebra on the right. Multiplicity factors may be attached to the right factor, on which the incoming algebra acts trivially. Use the same decomposition at every site. [Bravyi–Vyalyi, Theorem 3](https://arxiv.org/abs/quant-ph/0308021)

For an ordered pair of sectors a,b the restriction of h is a positive operator on `H_a^R ⊗ H_b^L`, tensored with identities. Make one edge a→b for each eigenvalue with multiplicity, with that eigenvalue as its weight. In a ring sector sequence, these bond Hilbert spaces are disjoint tensor factors, so choosing an eigenvector on each factor gives a simultaneous orthonormal eigenbasis. Ring energies are exactly the weights of length-N closed walks with specified starting bond. For an open window the same construction gives the spectra of products and sums of its internal bond operators, with unused endpoint factors free.

A zero-cost simple directed cycle produces periodic zero eigenvectors at every sufficiently large multiple of its length. A cycle of length >1 allows distinct rotations with different sector sequences. Two zero loops in distinct sectors also give distinct sector sequences, while two zero eigenvectors on the same loop give independent choices in the bond tensor factors. Uniqueness therefore permits at most one zero-cost simple cycle, a single loop with a one-dimensional zero eigenspace. Existence follows because a sufficiently large frustration-free ring gives a zero closed walk. Denote the zero-loop vertex by 0.

## A positive local generator at the exact gap

Let alpha be the least positive edge weight, d the number of sectors, and Delta the smallest positive cost of a closed walk through 0. There is such a walk when there is any positive edge, because every ordered pair of nonempty sectors has a nonzero bond factor and hence at least one edge. The positive minimum exists because only finitely many sums of positive weights lie below any given bound. A minimizing walk can be padded with zero loops, while a ring configuration avoiding 0 has cost at least alpha floor(N/d), since every d consecutive edges in such a walk contain a positive edge. Consequently the eventual periodic gap is Delta.

Fix t ≥ d ceil(Delta/alpha) and take any hierarchy level with retained forward offset r ≥ 2t and at least r+2 sites. Inside that window, form the central generator on the first 2t+2 sites with central bond i=t. On each simultaneous bond eigenvector with positive central cost, either there is a 0 sector on each side of the central bond (endpoints included) or one side has t edges avoiding 0. The first case contains a positive closed walk through 0. The second case has weight at least alpha floor(t/d). Hence
`h_i (Σ_{a=-t}^t h_{i+a} − Delta I)`
is positive on every simultaneous bond eigenvector. Its translated sum gives the square truncated at forward offset t minus Delta H. Add all remaining retained pair products of the target hierarchy, positioned within the same window. Each is positive because the bond terms commute. This yields the exact translated sum prescribed by the target level and a positive local decomposition, hence a feasible SDP certificate. The same conclusion holds for either of the nearest-neighbor indexing conventions discussed in the source audit. Soundness gives equality.

## Exact overlap constraint and review

Let T translate one site to the right, A=h_0²−Delta h_0, and P_k=h_0 h_k. If F is the forward generating term with maximum offset r, and Q is the positive central generator with the remaining products added at the left anchor, direct expansion gives

    Q−F = (T^t−I) A + sum_{k=1}^t ((T^{t-k}−I)+(T^t−I)) P_k.

Factor each T^s−I as (T−I)(I+T+...+T^(s−1)). All terms of the resulting overlap variable fit in the window with its last site removed. This matches the unrestricted Hermitian correction in Eqs. (10)–(12), rather than only an equality after summing over a periodic ring. Either source cutoff retains an unbounded number of consecutive forward offsets, and the noted support condition holds for both at large enough n.

The independent reviewer reconstructed the commuting algebra, multiplicity, ring and open-window spectra, unique zero cycle and exact overlap certificate. The review explicitly conditioned the application on the source indexing and Hermitian variable; direct comparison to Eqs. (4), (9)–(13), and (17) supplies those hypotheses. This is a written theorem for commuting chains. Its broader priority assessment and formal verification are pending.
