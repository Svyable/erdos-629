# Small-shore transversal rigidity (Erdős #629)

The underlying problem asks for the least size of a bipartite graph not k-choosable. The existing repo proves n(2)=6. This packet does not claim the open general n(k) or the classical n(3)=14.

Exact new formalization targets:
- On arbitrary bipartite cross relation E, if every list has k>0 colours and the left shore has k vertices, failure of list colourability is equivalent to disjoint left lists and a universal right blocker for every left transversal. Each blocker has exactly that transversal as its list.
- There must be at least k^k right vertices adjacent to **every** left vertex. In particular fewer right vertices imply k-choosability. The witness on Fin k and (Fin k → Fin k) proves sharpness on complete bipartite graphs. In fact the exact iff is that the number of universal right vertices is < k^k, independently of the total right-shore size; the reverse direction embeds the full transversal family among the universal vertices and supplies arbitrary k-lists to all extra vertices.
- General seed palette inequality, with no restriction on shore size: for every finite palette P in a noncolourable assignment, k + #{left lists meeting P} ≤ |left shore| + |P|. Choose one extra colour from each unhit list; if the resulting palette has fewer than k colours, every right list retains a colour outside it. This is a reusable structural cut for larger-shore obstructions.

The complete bipartite threshold is elementary and known in the list-colouring literature; no historical priority claim. The universal-blocker and palette-budget formulation is a candidate reusable mechanism, not a claim of novelty. Source: https://www.erdosproblems.com/629 . Canonical graph bridge uses the repo's SimpleGraph.IsKChoosable definition in Solution.lean; no imported external proof.

Proof status is governed only by the exact-head dedicated CI. No Palomar submission. The regression script checks small finite systems and a missing-edge boundary perturbation; it is not the universal proof.
