# Audit bridge: Erdős 1029, PARTIAL

Every claim below is a Lean theorem about the Formal Conjectures definition of `classicalRamsey` / `diagonalRamsey`. Verification record for all rows: clean build exit 0 (`audit/cold-build.log`), and axioms within `propext, Classical.choice, Quot.sound` (`audit/FullAudit.log`, which covers every declaration in the package). Exact Lean signatures are in `RELEASE_MANIFEST.json`.

| Claim | Lean declaration (`Ramsey.`) | File | Hypotheses | Proof mechanism |
|---|---|---|---|---|
| R(s,t) (Formal Conjectures definition) = inf{n : Arrows n s t} | `classicalRamsey_eq_sInf` | `Ramsey/Basic.lean` | none | unfolding + Mathlib not_cliqueFree_iff_top_isContained |
| R(s,t) <= n iff Arrows n s t | `classicalRamsey_le_iff` | `Ramsey/Basic.lean` | none | finite Ramsey existence + transport monotonicity |
| n < R(s,t) iff not Arrows n s t | `lt_classicalRamsey_iff` | `Ramsey/Basic.lean` | none | negation of the previous |
| R(s,t) <= R(s',t') | `classicalRamsey_mono` | `Ramsey/Basic.lean` | s<=s', t<=t' | smaller cliques are easier |
| k -> R(k,k) is monotone | `diagonalRamsey_mono` | `Ramsey/Basic.lean` | none | specialisation |
| R(s,t) = R(t,s) | `classicalRamsey_comm` | `Ramsey/Basic.lean` | none | swap colours by complement |
| R(s+1,t+1) <= R(s,t+1) + R(s+1,t) | `classicalRamsey_succ_succ_le` | `Ramsey/Basic.lean` | 0 < s+t (false at s=t=0) | red/blue neighbourhood split |
| R(s,t) <= C(s+t-2, s-1) | `classicalRamsey_le_choose` | `Ramsey/Basic.lean` | s,t >= 1 | induction + Pascal |
| R(k+1,k+1) <= C(2k,k) | `diagonalRamsey_succ_le_centralBinom` | `Ramsey/Basic.lean` | none | specialisation |
| R(k+1,k+1) <= sum_{i<=k} C(k,i)^2 | `diagonalRamsey_succ_le_sum_sq` | `Ramsey/Basic.lean` | none | Mathlib Nat.sum_range_choose_sq |
| R(k+1,k+1) <= 4^k | `diagonalRamsey_succ_le_four_pow` | `Ramsey/Basic.lean` | none | Mathlib Nat.centralBinom_le_four_pow |
| generic: ∣events∣*B < (d+1)*∣outcomes∣ gives an outcome with <= d bad events | `exists_card_bad_le` | `Ramsey/Counting.lean` | each event fibre has size <= B | double counting |
| 2*C(n,k) < (d+1)*2^C(k,2) -> n-d < R(k,k) | `sub_lt_diagonalRamsey` | `Ramsey/Counting.lean` | k >= 1 (d<=n not needed) | few bad events + delete one vertex per event |
| 2*C(n,k) < 2^C(k,2) -> n < R(k,k) | `lt_diagonalRamsey_of_two_mul_choose_lt` | `Ramsey/Counting.lean` | k >= 1 | d = 0 |
| n - floor(2*C(n,k)/2^C(k,2)) < R(k,k) | `sub_div_lt_diagonalRamsey` | `Ramsey/Counting.lean` | k >= 1, any n | Euclidean division |
| R(3,3) = 6 | `diagonalRamsey_three` | `Ramsey/Small.lean` | none | recurrence; pentagon |
| R(3,4) = 9 | `classicalRamsey_three_four` | `Ramsey/Small.lean` | none | handshake parity; circulant graph on 8 vertices with differences {1,4,7} |
| R(4,4) = 18 | `diagonalRamsey_four` | `Ramsey/Small.lean` | none | 9+9 recurrence; Paley graph on 17 vertices, reduced by translation to the neighbourhood of 0 |
| k*2^(k/2)/(e*sqrt 2) < R(k,k) | `first_moment_lt_diagonalRamsey` | `Ramsey/Asymptotic.lean` | k >= 1 | first moment + Stirling lower bound |
| k*2^(k/2)/e - 2^(k/2)*2/sqrt(2*pi*k) < R(k,k) | `alteration_lt_diagonalRamsey` | `Ramsey/Asymptotic.lean` | k >= 1 | alteration + Stirling lower bound |
| 1/(e*sqrt 2) < R(k,k)/(k*2^(k/2)) | `ratio_gt_first_moment` | `Ramsey/Asymptotic.lean` | k >= 1 | division |
| 1/e - 1/k < R(k,k)/(k*2^(k/2)) | `ratio_gt_alteration` | `Ramsey/Asymptotic.lean` | k >= 1 | division |
| for c < 1/e, eventually c < R(k,k)/(k*2^(k/2)) | `eventually_lt_ratio` | `Ramsey/Asymptotic.lean` | c < 1/e | limit of 1/e - 1/k |
| the conjecture's limit statement iff every real c is eventually exceeded (restatement only) | `erdos_1029_iff` | `Ramsey/Asymptotic.lean` | none | definition of Tendsto atTop |

### Local lemma and Spencer's bound: `Ramsey/LocalLemma.lean`

A(S) is the set of outcomes avoiding every event in S; "in" and "n" denote inclusion and intersection where sets are involved.

| Claim | Lean declaration (`Ramsey.`) | File | Hypotheses | Proof mechanism |
|---|---|---|---|---|
| inserting the events N one at a time: (1 - #N*x)*#A(T) <= #A(T u N) | `mul_card_avoid_le_union` | `Ramsey/LocalLemma.lean` | x >= 0, T and N disjoint, conditional bound x for each j in N | telescoping insertion |
| #(A(S) n E_i) <= x*#A(S) for all S in I, i in I not in S | `card_avoid_inter_le` | `Ramsey/LocalLemma.lean` | x >= 0, #Gamma_i <= D, p <= x(1-Dx), conditional bound p against every collection of non-neighbours | strong induction on S |
| some outcome avoids every event in I | `avoid_nonempty` | `Ramsey/LocalLemma.lean` | as above, x < 1, outcomes nonempty | induction on S |
| some outcome avoids every event in I | `avoid_nonempty_of_four_mul_le` | `Ramsey/LocalLemma.lean` | D >= 1, 4Dp <= 1, same conditional bound | x = 1/(2D) |
| #{C in A : F in C} * 2^#F <= #A | `card_superset_mul_le` | `Ramsey/LocalLemma.lean` | A closed under removing subsets of F | injection (C,X) -> C minus X |
| #{C in A : F disjoint C} * 2^#F <= #A | `card_disjoint_mul_le` | `Ramsey/LocalLemma.lean` | A closed under adding subsets of F | injection (C,X) -> C union X |
| #(A(T) n Mono_S) * 2^C(#S,2) <= 2*#A(T) | `card_avoid_inter_monoEvent_mul_le` | `Ramsey/LocalLemma.lean` | S in V, every member of T edge-disjoint from S | the two injections; T is an arbitrary collection |
| number of k-subsets of V sharing an edge with S <= C(k,2)*C(#V-2,k-2) | `card_edgeNeighbours_le` | `Ramsey/LocalLemma.lean` | S a k-subset of V | union bound over the edges of S |
| 8*C(k,2)*C(n-2,k-2) <= 2^C(k,2) -> n < R(k,k) | `lt_diagonalRamsey_of_local` | `Ramsey/LocalLemma.lean` | k >= 2 | local lemma with p = 2/2^C(k,2) |
| a*(sqrt2/e)*k*2^(k/2) < R(k,k) | `local_lt_diagonalRamsey` | `Ramsey/LocalLemma.lean` | k >= 2, a > 0, 2e^2 k^2 a^k <= a^2 | finite criterion + x^m/m! <= exp x |
| for c < sqrt2/e, eventually c < R(k,k)/(k*2^(k/2)) | `eventually_lt_ratio_spencer` | `Ramsey/LocalLemma.lean` | c < sqrt2/e | k^2 a^k -> 0 for a < 1 |

## Connection to the Formal Conjectures statement

| Check | Evidence |
|---|---|
| `graphRamsey`, `classicalRamsey`, `diagonalRamsey` match upstream commit 384a0d0 | upstream text extracted into `audit/UpstreamCheck.lean`; equality with the package's `classicalRamsey` and `diagonalRamsey` proved by `rfl` |
| `Ramsey.ratio` is the quantity in Problem 1029 | `upstream_erdos_1029_iff`: the upstream limit statement holds iff every real c is eventually below `ratio k` (an equivalence, not a proof of either side) |
| Minimality is handled correctly | `classicalRamsey_eq_sInf`, `classicalRamsey_le_iff`, `lt_classicalRamsey_iff` |

The upstream library itself was not compiled here: it pins Lean and Mathlib v4.36.0, and this package uses v4.37.1.

## Verification chain

No Python mathematical certificates are used or required. The chain is Lean only:

| Check | Command | Result |
|---|---|---|
| Clean project build, cached dependencies | `rm -rf .lake/build`, then `lake build Ramsey` | exit 0 |
| Axioms of every constant in the package | `lake env lean -M 3072 audit/FullAudit.lean` | exit 0; 94 source and 94 generated declarations, 0 violations |
| `#print axioms` for the headline theorems, and restatements | `lake env lean -M 3072 audit/AxiomAudit.lean` | exit 0 |
| Upstream definitions | `lake env lean -M 3072 audit/UpstreamCheck.lean` | exit 0 |

## External Theorems Ledger

**Zero external theorems used.** Every argument is proved in this package or in Mathlib. The names Erdős, Szekeres, Greenwood, Gleason, Lovász and Spencer are historical attribution, not assumptions. Main Mathlib lemmas:

| Mathlib lemma | Used for | Range required | Instantiated at |
|---|---|---|---|
| `Stirling.le_factorial_stirling` | `pow_div_factorial_le` | all n | k >= 1 |
| `Nat.choose_le_pow_div` | expected number of bad sets | all r, n | r = k |
| `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow` | double counting | finite sets | colourings × coloured k-sets |
| `Sym2.card_image_offDiag` | number of edges is C(n,2) | finite sets | vertex sets |
| `SimpleGraph.sum_degrees_eq_twice_card_edges` | parity step in R(3,4) <= 9 | finite graphs | 9 vertices |
| `Real.pow_div_factorial_le_exp` | explicit local-lemma bound | x >= 0, all n | x = k, n = k-2 |
| `tendsto_pow_const_mul_const_pow_of_abs_lt_one` | eventual bound | abs r < 1 | power 2, r = a in (0,1) |
| `Finset.card_biUnion_le_card_mul` | neighbourhood bound | finite sets | edges of S |
| `Nat.sum_range_choose_sq`, `Nat.centralBinom_le_four_pow` | upper-bound corollaries | all n | n = k |

The Lovász local lemma and Spencer's bound are proved in this package, not cited as assumptions.

## Omissions and limitations

- Erdos Problem 1029 (divergence of R(k)/(k*2^(k/2))) is neither proved nor refuted; no divergence statement is verified.
- The strongest asymptotic result covers every constant c < sqrt(2)/e. The endpoint c = sqrt(2)/e is not claimed.
- All mathematical results are classical. The constant sqrt(2)/e equals Spencer's 1975 constant and does not improve it.
- The eventual bounds give no explicit threshold in k; local_lt_diagonalRamsey gives an explicit sufficient condition instead.
- The Formal Conjectures library was not compiled here (it pins Lean and Mathlib v4.36.0; this package uses v4.37.1). Its three definitions were extracted verbatim and shown equal to the package definitions by rfl under Mathlib v4.37.1.
- The clean build removed only the project's own build directory and reused cached dependencies through a local .lake/packages link. A build with freshly downloaded dependencies was not run.
- Lean emits advisory 'module system' import warnings; there are no errors.
- Verification is by the Lean kernel during compilation; no independent external checker was run.
