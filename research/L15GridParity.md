# L15 without general planar topology: finite grid parity and square-root transport

2026-12-07 (Chicago). Written proof candidate and exact finite algebra replay. No Lean compilation, independent review, novelty or solution claim. Complements #72 without changing its branch. The intended target is the square-root input actually used by the imported Riemann map, not a new general Jordan curve theorem.

## 1. Sufficient statement

Let f be entire, B real, and D a nonempty connected component of {|f| < B}. For every continuous g:D -> C* there is a continuous h:D -> C* with h^2=g. This is stronger than the holomorphic square-root property required by #72's roadmap. Prove it directly by showing that transport of a square root around every loop returns the original root.

D is open and path connected. The square map on C* is a two-sheeted covering; use path lifting and homotopy invariance, or prove these specific transport facts via local square roots. Mathlib's current documentation has Complex.CoveringMap, Topology.Homotopy.Lifting and Complex.BranchLogRoot; the exact APIs on the repository pin must be checked.

## 2. Replace a loop by a rectilinear lattice walk

For a continuous based loop gamma in D, compactness gives a uniform positive distance from its image to C\D (if D=C use any positive radius). Choose a translated square grid through the basepoint with mesh sufficiently smaller than this distance, and subdivide the parameter interval by uniform continuity. Round each subdivision point to a lattice vertex, keeping the endpoints at the basepoint. Join consecutive vertices by horizontal then vertical grid segments. All such segments, parametrized on the same subdivision intervals, stay uniformly close to gamma: for mesh eta and original oscillation <= eta, the rectilinear walk is within 6 eta of gamma. Choose 6 eta below the neighborhood radius. The pointwise straight-line homotopy therefore lies in D and fixes the basepoint. The walk may have repetitions, crossings and backtracking. No simple polygon requirement.

## 3. Finite parity filling (the only combinatorial lemma)

Reduce the walk's traversed edges modulo two. Denote horizontal edge [(i,j),(i+1,j)] by H(i,j), vertical [(i,j),(i,j+1)] by V(i,j), with coefficients in F_2. Every vertex has even incident degree, i.e.

    H(i-1,j)+H(i,j)+V(i,j-1)+V(i,j)=0.

The finite edge chain has even total vertical crossings in every horizontal strip: sum the vertex equation over the vertices at heights <= j inside a large rectangle containing the support. The internal edges cancel, leaving sum_i V(i,j)=0.

Select the closed unit cell with lower left corner (i,j) iff

    P(i,j) = sum_{k<=i} V(k,j) = 1 in F_2.

This has finite support by the strip identity. The vertical boundary coefficient is P(i-1,j)+P(i,j)=V(i,j). Summing the vertex relation over k<=i gives P(i,j-1)+P(i,j)=H(i,j). Thus the mod-two boundary of the selected cells is exactly the original parity chain. This works for any finite even-degree chain, not just simple cycles. It is an identity on finite arrays and requires neither winding numbers nor Jordan separation.

## 4. Maximum modulus puts every selected cell in D

Let K be the union of the selected closed cells, geometrically scaled and translated to the actual grid. If K is empty this step is vacuous. Every point of the topological boundary of K lies on an exposed edge (including vertices): an interior point of a cell is interior to K; at an edge midpoint boundary requires one selected and one unselected incident cell; at a boundary vertex at least one of four incident cells is selected and one is not, hence some neighboring pair differs. Each exposed edge has boundary coefficient 1, so belongs to the original walk in D.

K is compact. Let M=max on K of |f|. If M>=B, a maximizing point cannot be on its boundary; it is interior, contradicting the local maximum modulus principle unless f is constant. The constant case also contradicts the nonempty sublevel hypothesis. Hence all K lies in {|f|<B}. For each selected cell, move horizontally across its maximal contiguous selected run to an exposed vertical edge. This joins every point of the cell to the walk by a path in K. Consequently each selected cell is in the original connected component D. This argument does not need a theorem about complementary components.

## 5. Cancel edge transport signs

Choose either root of g(v) at each vertex v of the finite union of the walk and selected cells. Each oriented edge has a sign in {+1,-1}: start transport at the chosen root at its initial vertex; the endpoint is that sign times the chosen root at the terminal vertex. Reversing an edge preserves its sign; changing the starting root changes the whole lift by -1 (uniqueness). Thus the sign of a concatenated closed walk is the product of its edge signs, depending only on parity.

Every selected cell has sign +1 around its boundary: the entire closed square lies in D, so its boundary contracts within the square to a point. Equivalently use a continuous square root of g on a slightly enlarged open rectangle contained in D, which is convex. Multiply these cell identities. Internal edges occur twice and cancel, leaving exactly the parity boundary by Section 3. Therefore the original grid walk has sign +1, including when no cells are selected. By the homotopy in Section 2, the original loop has sign +1.

Fix a basepoint and one root there. Define h(x) by transport along any path to x. The loop result and reversal show path independence. On a sufficiently small ball around x, a local continuous square root exists; choose its sign to match h(x). Transport along straight segments in that ball shows h agrees there with this local root, hence h is continuous. Pointwise h^2=g. This proves the sufficient statement on paper.

## 6. Formalization contracts and integration

- Finite rectangular lattice: closed parity chain implies exists finite cell mask with exactly that boundary. Prefer a rectangular Fin-indexed array with padded zero edges to an infinite lattice formalism.
- Cell geometry: union compact; boundary covered by exposed edges; every selected cell joins a boundary edge by a horizontal run. Use affine coordinates in C, no Jordan theorem.
- Entire maximum: a compact union with boundary contained in the strict sublevel is contained in that sublevel; derive same-component membership using the run paths.
- Polygonal approximation: uniform closeness and straight-line homotopy, basepoint fixed.
- Two-sheet transport: local roots, lift uniqueness, edge signs, square cancellation, path-independent global root. Verify APIs on the pinned toolchain.
- Refactor the Riemann mapping port and LegacyCenteredDiskMap adapter so the input is preconnectedness plus the square-root property rather than IsSimplyConnected. Preserve the exact Riemann map and final comparator statement. Alternatively derive IsSimplyConnected afterwards from the resulting disk homeomorphism; do not use this to prove the square-root premise.

The paper argument does not establish that the grid route needs fewer Lean lines or less runtime than the complement criterion. The benefit is an explicit finite invariant and separable acceptance contracts. Audit the refactor for every remaining use of IsSimplyConnected, and do not declare #514(ii) closed until its final exact statement builds, axiom audit passes and independent Comparator replay succeeds.

## 7. Exact finite replay and falsifiers

Run `python3 research/l15_grid_parity.py`. The test enumerates all 2^16=65,536 closed edge chains on a 4-by-4 cell grid using a spanning-tree fundamental-cycle basis (all horizontal edges and the leftmost vertical edges form the tree). This is not enumeration by the square-boundary basis used for reconstruction. Gray-code enumeration plus exact set symmetric difference checks every returned boundary. Both open-chain negative controls are rejected. Executed locally on 2026-12-07: `65536 closed chains; 2 open-chain controls rejected`. This tests the finite identity only, not the continuum, maximum principle, transport, or Lean.

Mathematical negative control: on D=C* with g(z)=z, transport around the unit circle changes sign, and the grid fill cannot remain in D. The entire-function sublevel hypothesis is essential to the maximum-modulus step: f(z)=1/z on C* yields an exterior annulus-like sublevel and a hole.

References for existing tools (current docs, not a verified pin): https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Homotopy/Lifting.html and https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Complex/BranchLogRoot.html. Classical equivalence of square-root and simply-connected domain criteria is known; no historical priority claim.

## 8. Stronger compact-frontier interface (implementation update)

The pinned Mathlib v4.35.0-rc2 source, `Mathlib/Analysis/Complex/AbsMax.lean`, contains `Complex.exists_mem_frontier_isMaxOn_norm` (verified from the tagged source: https://github.com/leanprover-community/mathlib4/blob/v4.35.0-rc2/Mathlib/Analysis/Complex/AbsMax.lean). For compact K and entire f, a strict bound on frontier K therefore gives a strict bound on K, without an additional identity theorem argument.

There is also no need to show each cell joins an exposed edge. For open U in C and a component D of U, U\\D is open, as is D. If compact K is contained in U and frontier K is contained in D, then K\\D is closed (compact K is closed and D open) and equals interior K intersect (U\\D), so it is open. Since C is connected and K is proper, this set is empty. Combining the two results gives the exact interface: for any compact K whose frontier lies in D, K is contained in D. No connectedness or regularity requirement on K.

Implemented as four Lean candidates in `Erdos514/GridFill.lean` and added to the exact-head CI axiom audit. The six grid algebra candidates and four frontier candidates are now checked together. Local Lean is unavailable; no kernel verification is claimed before CI. The outstanding geometry is only that the frontier of a finite grid-cell union is contained in the exposed edges, not how its cells connect to the walk.
