# Handoff: thread A (Lean 4 partial), after iteration 2

Final audit done: 94 source declarations, standard axioms only. The four original modules are byte-identical to iteration 1.

New in `Ramsey/LocalLemma.lean`: `avoid_nonempty` and `avoid_nonempty_of_four_mul_le` (generic counting local lemma), `lt_diagonalRamsey_of_local`, `local_lt_diagonalRamsey`, `eventually_lt_ratio_spencer` (every c < sqrt2/e).

Erdos 1029 remains open. Sharpening constants inside the symmetric local lemma does not change the limit sqrt2/e: the k-set events have about n^(k-2) neighbours, and the constant disappears under the k-th root. Divergence needs a different idea.

Pitfalls: R(s+1,t+1) <= R(s,t+1)+R(s+1,t) is false at s=t=0. Use `mem_avoid`, not `rw [avoid, mem_filter]` (decidability instances differ).
