import Ramsey.Counting
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Lower bounds in the normalisation of Erdős Problem 1029

The problem asks whether `R(k) / (k * 2^(k/2)) → ∞`. Here we prove the classical bounds
`1/(e√2) < R(k) / (k * 2^(k/2))` for every `k ≥ 1` (first moment) and
`1/e - 1/k ≤ R(k) / (k * 2^(k/2))` for every `k ≥ 1` (alteration).
-/

namespace Ramsey

open SimpleGraph Finset Real Filter

/-- The normalised diagonal Ramsey number appearing in Erdős Problem 1029. -/
noncomputable def ratio (k : ℕ) : ℝ :=
  (diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))

theorem half_pow_pow (k : ℕ) :
    ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ k = 2 ^ k.choose 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [← rpow_mul_natCast (by norm_num), ← rpow_natCast 2 (k.choose 2),
    ← rpow_add (by norm_num), Nat.cast_choose_two ℝ k]
  congr 1
  ring

/-- Stirling in the form used below: `(k/e)^k / k! ≤ 1/√(2πk)`. -/
theorem pow_div_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) / exp 1) ^ k / (k.factorial : ℝ) ≤ 1 / √(2 * π * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(2 * π * k) := sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) hs, one_mul, mul_comm]
  exact Stirling.le_factorial_stirling k

theorem two_div_sqrt_lt_one {k : ℕ} (hk : 1 ≤ k) : 2 / √(2 * π * k) < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (2 : ℝ) < √(2 * π * k) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith [pi_gt_three]
  rw [div_lt_one (by linarith)]
  exact h4

/-- The expected number of monochromatic `k`-sets on `n ≤ a * k * 2^(k/2) / e` vertices. -/
theorem two_mul_choose_div_le {n k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (hn : (n : ℝ) ≤ a * (k * (2 : ℝ) ^ ((k : ℝ) / 2) / exp 1)) :
    2 * (n.choose k : ℝ) / 2 ^ k.choose 2
      ≤ a ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) * (2 / √(2 * π * k)) := by
  set s : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2) with hs
  have hspos : 0 < s := by positivity
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (n : ℝ) ^ k ≤ a ^ k * ((k : ℝ) / exp 1) ^ k * (2 ^ k.choose 2 * s) := by
    calc (n : ℝ) ^ k ≤ (a * (k * s / exp 1)) ^ k := pow_le_pow_left₀ (by positivity) hn k
      _ = a ^ k * ((k : ℝ) / exp 1) ^ k * s ^ k := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ = _ := by rw [hs, half_pow_pow]
  have h3 := pow_div_factorial_le hk
  rw [div_le_iff₀ (by positivity)]
  calc 2 * (n.choose k : ℝ)
      ≤ 2 * (a ^ k * ((k : ℝ) / exp 1) ^ k * (2 ^ k.choose 2 * s) / k.factorial) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 2 * a ^ k * s * 2 ^ k.choose 2 * (((k : ℝ) / exp 1) ^ k / k.factorial) := by ring
    _ ≤ 2 * a ^ k * s * 2 ^ k.choose 2 * (1 / √(2 * π * k)) := by gcongr
    _ = _ := by ring

/-- **Explicit first-moment bound**: `R(k) > k 2^(k/2) / (e√2)` for every `k ≥ 1`. -/
theorem first_moment_lt_diagonalRamsey {k : ℕ} (hk : 1 ≤ k) :
    1 / √2 * (k * (2 : ℝ) ^ ((k : ℝ) / 2) / exp 1) < diagonalRamsey k := by
  set x : ℝ := 1 / √2 * (k * (2 : ℝ) ^ ((k : ℝ) / 2) / exp 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have h := two_mul_choose_div_le (n := ⌊x⌋₊) hk (a := 1 / √2) (by positivity) (Nat.floor_le hx0)
  have hcancel : (1 / √2) ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) = 1 := by
    have : (2 : ℝ) ^ ((k : ℝ) / 2) = √2 ^ k := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast (by norm_num)]
      congr 1; ring
    rw [this, ← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  rw [hcancel, one_mul] at h
  have h' := h.trans_lt (two_div_sqrt_lt_one hk)
  rw [div_lt_one (by positivity)] at h'
  have hlt := lt_diagonalRamsey_of_two_mul_choose_lt (n := ⌊x⌋₊) hk (by exact_mod_cast h')
  calc x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    _ ≤ diagonalRamsey k := by exact_mod_cast hlt

/-- **Explicit alteration bound**:
`k 2^(k/2) / e - 2^(k/2) * 2/√(2πk) < R(k)` for every `k ≥ 1`. -/
theorem alteration_lt_diagonalRamsey {k : ℕ} (hk : 1 ≤ k) :
    k * (2 : ℝ) ^ ((k : ℝ) / 2) / exp 1 - (2 : ℝ) ^ ((k : ℝ) / 2) * (2 / √(2 * π * k))
      < diagonalRamsey k := by
  set x : ℝ := k * (2 : ℝ) ^ ((k : ℝ) / 2) / exp 1 with hx
  have hx0 : 0 ≤ x := by positivity
  have h := two_mul_choose_div_le (n := ⌊x⌋₊) hk (a := 1) zero_le_one
    (by rw [one_mul]; exact Nat.floor_le hx0)
  rw [one_pow, one_mul] at h
  have hdiv : ((2 * ⌊x⌋₊.choose k / 2 ^ k.choose 2 : ℕ) : ℝ)
      ≤ 2 * (⌊x⌋₊.choose k : ℝ) / 2 ^ k.choose 2 := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    push_cast; rfl
  have hR := sub_div_lt_diagonalRamsey ⌊x⌋₊ hk
  have hR' : (⌊x⌋₊ : ℝ) + 1 ≤ diagonalRamsey k
      + ((2 * ⌊x⌋₊.choose k / 2 ^ k.choose 2 : ℕ) : ℝ) := by
    have : ⌊x⌋₊ + 1 ≤ diagonalRamsey k + 2 * ⌊x⌋₊.choose k / 2 ^ k.choose 2 := by omega
    exact_mod_cast this
  have := Nat.lt_floor_add_one x
  linarith

/-- `R(k) / (k 2^(k/2)) > 1/(e√2)` for every `k ≥ 1`. -/
theorem ratio_gt_first_moment {k : ℕ} (hk : 1 ≤ k) : 1 / (exp 1 * √2) < ratio k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ratio, lt_div_iff₀ (by positivity)]
  refine lt_of_eq_of_lt ?_ (first_moment_lt_diagonalRamsey hk)
  field_simp

/-- `R(k) / (k 2^(k/2)) > 1/e - 1/k` for every `k ≥ 1`. -/
theorem ratio_gt_alteration {k : ℕ} (hk : 1 ≤ k) : 1 / exp 1 - 1 / k < ratio k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
  rw [ratio, lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt ?_ (alteration_lt_diagonalRamsey hk)
  have h := mul_le_mul_of_nonneg_left (two_div_sqrt_lt_one hk).le hs.le
  have e : (1 / exp 1 - 1 / (k : ℝ)) * (k * (2 : ℝ) ^ ((k : ℝ) / 2))
      = k * (2 : ℝ) ^ ((k : ℝ) / 2) / exp 1 - (2 : ℝ) ^ ((k : ℝ) / 2) * 1 := by
    field_simp
  rw [e]
  linarith

/-- Every constant below `1/e` is eventually exceeded by the ratio of Problem 1029.
The open problem asks for this for *every* real constant. -/
theorem eventually_lt_ratio {c : ℝ} (hc : c < 1 / exp 1) : ∀ᶠ k : ℕ in atTop, c < ratio k := by
  have ht : Tendsto (fun k : ℕ => 1 / exp 1 - 1 / (k : ℝ)) atTop (nhds (1 / exp 1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hc, eventually_ge_atTop 1] with k h1 h2
  exact h1.trans (ratio_gt_alteration h2)

/-- Exact restatement of Problem 1029 in terms of `ratio`: the conjecture holds iff every real
constant is eventually exceeded. (This does not prove the conjecture.) -/
theorem erdos_1029_iff :
    Tendsto (fun k : ℕ ↦ (SimpleGraph.diagonalRamsey k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) atTop atTop
      ↔ ∀ c : ℝ, ∀ᶠ k : ℕ in atTop, c < ratio k :=
  tendsto_atTop'.trans ⟨fun h c => by
    obtain ⟨a, ha⟩ := h (Set.Ioi c) (Ioi_mem_atTop c)
    exact eventually_atTop.2 ⟨a, ha⟩, fun h s hs => by
    obtain ⟨c, hc⟩ := mem_atTop_sets.1 hs
    obtain ⟨a, ha⟩ := eventually_atTop.1 (h c)
    exact ⟨a, fun b hb => hc _ (ha b hb).le⟩⟩

end Ramsey
