import Ramsey
import Mathlib.Analysis.Complex.ExponentialBounds
open Ramsey
#print axioms classicalRamsey_eq_sInf
#print axioms classicalRamsey_le_iff
#print axioms lt_classicalRamsey_iff
#print axioms classicalRamsey_mono
#print axioms diagonalRamsey_mono
#print axioms classicalRamsey_comm
#print axioms classicalRamsey_succ_succ_le
#print axioms classicalRamsey_le_choose
#print axioms diagonalRamsey_succ_le_centralBinom
#print axioms diagonalRamsey_succ_le_sum_sq
#print axioms diagonalRamsey_succ_le_four_pow
#print axioms exists_card_bad_le
#print axioms sub_lt_diagonalRamsey
#print axioms lt_diagonalRamsey_of_two_mul_choose_lt
#print axioms sub_div_lt_diagonalRamsey
#print axioms diagonalRamsey_three
#print axioms classicalRamsey_three_four
#print axioms diagonalRamsey_four
#print axioms first_moment_lt_diagonalRamsey
#print axioms alteration_lt_diagonalRamsey
#print axioms ratio_gt_first_moment
#print axioms ratio_gt_alteration
#print axioms eventually_lt_ratio
#print axioms erdos_1029_iff
#print axioms card_avoid_inter_le
#print axioms avoid_nonempty
#print axioms avoid_nonempty_of_four_mul_le
#print axioms mul_card_avoid_le_union
#print axioms card_superset_mul_le
#print axioms card_disjoint_mul_le
#print axioms card_avoid_inter_monoEvent_mul_le
#print axioms card_edgeNeighbours_le
#print axioms lt_diagonalRamsey_of_local
#print axioms local_lt_diagonalRamsey
#print axioms eventually_lt_ratio_spencer
-- exact shapes of the headline statements, on the Formal Conjectures definition
example (n k d : ℕ) (hk : 2 ≤ k) (_ : d ≤ n)
    (h : 2 * n.choose k < (d + 1) * 2 ^ k.choose 2) :
    n - d < SimpleGraph.classicalRamsey k k := sub_lt_diagonalRamsey (by omega) h
example : SimpleGraph.classicalRamsey 3 3 = 6 := diagonalRamsey_three
example : SimpleGraph.classicalRamsey 4 4 = 18 := diagonalRamsey_four
example (c : ℝ) (hc : c < 1 / Real.exp 1) :
    ∀ᶠ k : ℕ in Filter.atTop, c < (SimpleGraph.diagonalRamsey k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := eventually_lt_ratio hc
example (c : ℝ) (hc : c < √2 / Real.exp 1) :
    ∀ᶠ k : ℕ in Filter.atTop, c < (SimpleGraph.diagonalRamsey k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := eventually_lt_ratio_spencer hc
-- a rational constant below √2/e
example : ∀ᶠ k : ℕ in Filter.atTop, (13 / 25 : ℝ) < (SimpleGraph.diagonalRamsey k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
  refine eventually_lt_ratio_spencer ?_
  rw [lt_div_iff₀ (Real.exp_pos 1)]
  have h1 := Real.exp_one_lt_d9
  have h2 : (1.4142 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith
