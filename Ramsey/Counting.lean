import Ramsey.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Finite counting of colourings and the alteration theorem

A colouring of the complete graph on `V` is a subset `C` of the edge universe `pairs V`.
-/

namespace Ramsey

open SimpleGraph Finset

/-- Generic first-moment lemma: if each event is hit by at most `B` outcomes and
`|events| * B < (d+1) * |Ω|`, some outcome hits at most `d` events. -/
theorem exists_card_bad_le {Ω E : Type*} (outcomes : Finset Ω) (events : Finset E)
    (r : Ω → E → Prop) [∀ a b, Decidable (r a b)] {B d : ℕ}
    (hB : ∀ e ∈ events, #{ω ∈ outcomes | r ω e} ≤ B)
    (h : #events * B < (d + 1) * #outcomes) :
    ∃ ω ∈ outcomes, #{e ∈ events | r ω e} ≤ d := by
  by_contra hcon
  push Not at hcon
  have h1 : #outcomes * (d + 1) ≤ ∑ ω ∈ outcomes, #{e ∈ events | r ω e} := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hcon
  have h2 : ∑ ω ∈ outcomes, #{e ∈ events | r ω e} = ∑ e ∈ events, #{ω ∈ outcomes | r ω e} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have h3 : ∑ e ∈ events, #{ω ∈ outcomes | r ω e} ≤ #events * B := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hB
  rw [mul_comm] at h1
  omega

section Fibres
variable {ε : Type*} [DecidableEq ε]

/-- At most `2^(|E|-|F|)` subsets of `E` contain a prescribed `F ⊆ E`. -/
theorem card_filter_superset_le {E F : Finset ε} (hF : F ⊆ E) :
    #{C ∈ E.powerset | F ⊆ C} ≤ 2 ^ (#E - #F) := by
  rw [← card_sdiff_of_subset hF, ← card_powerset]
  refine card_le_card_of_injOn (· \ F) ?_ ?_
  · intro C hC
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hC
    rw [mem_coe, mem_powerset]
    exact sdiff_subset_sdiff hC.1 (Subset.refl F)
  · intro C hC D hD h
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hC hD
    simp only at h
    rw [← sdiff_union_of_subset hC.2, h, sdiff_union_of_subset hD.2]

/-- At most `2^(|E|-|F|)` subsets of `E` avoid a prescribed `F ⊆ E`. -/
theorem card_filter_disjoint_le {E F : Finset ε} (hF : F ⊆ E) :
    #{C ∈ E.powerset | Disjoint F C} ≤ 2 ^ (#E - #F) := by
  rw [← card_sdiff_of_subset hF, ← card_powerset]
  refine card_le_card fun C hC => ?_
  simp only [mem_filter, mem_powerset] at hC ⊢
  exact subset_sdiff.2 ⟨hC.1, hC.2.symm⟩

end Fibres

variable {α : Type*} [DecidableEq α]

/-- The unordered pairs of distinct elements of `S`. -/
def pairs (S : Finset α) : Finset (Sym2 α) := S.offDiag.image Sym2.mk.uncurry

theorem card_pairs (S : Finset α) : #(pairs S) = (#S).choose 2 := Sym2.card_image_offDiag S

theorem pairs_mono {S T : Finset α} (h : S ⊆ T) : pairs S ⊆ pairs T :=
  image_subset_image (offDiag_mono h)

/-- The graph of red edges of a colouring. -/
def red (C : Finset (Sym2 α)) : SimpleGraph α := fromEdgeSet (C : Set (Sym2 α))

theorem pairs_subset_of_isClique {C : Finset (Sym2 α)} {S : Finset α}
    (h : (red C).IsClique (S : Set α)) : pairs S ⊆ C := by
  intro e he
  simp only [pairs, mem_image, mem_offDiag, Prod.exists] at he
  obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := he
  have := h ha hb hab
  simpa [red, hab] using this

theorem disjoint_pairs_of_isClique_compl {C : Finset (Sym2 α)} {S : Finset α}
    (h : (red C)ᶜ.IsClique (S : Set α)) : Disjoint (pairs S) C := by
  rw [Finset.disjoint_left]
  intro e he heC
  simp only [pairs, mem_image, mem_offDiag, Prod.exists] at he
  obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := he
  have := (compl_adj _ _ _).1 (h ha hb hab)
  exact this.2 (by simpa [red, hab] using heC)

/-- The bad event `(S, c)`: all pairs in `S` have colour `c` (`true` is red). -/
def Bad (C : Finset (Sym2 α)) (e : Finset α × Bool) : Prop :=
  if e.2 then pairs e.1 ⊆ C else Disjoint (pairs e.1) C

instance (C : Finset (Sym2 α)) (e : Finset α × Bool) : Decidable (Bad C e) := by
  unfold Bad; infer_instance

/-- Some colouring of `K_V` has at most `d` monochromatic `k`-sets, provided
`2 * C(|V|,k) < (d+1) * 2^C(k,2)`. -/
theorem exists_colouring_few_bad (V : Finset α) {k d : ℕ}
    (h : 2 * (#V).choose k < (d + 1) * 2 ^ k.choose 2) :
    ∃ C : Finset (Sym2 α),
      #{e ∈ V.powersetCard k ×ˢ (univ : Finset Bool) | Bad C e} ≤ d := by
  rcases lt_or_ge (#V) k with hk | hk
  · refine ⟨∅, ?_⟩
    simp [powersetCard_eq_empty.2 hk]
  have hK : k.choose 2 ≤ (#V).choose 2 := Nat.choose_le_choose 2 hk
  have hfib : ∀ e ∈ V.powersetCard k ×ˢ (univ : Finset Bool),
      #{C ∈ (pairs V).powerset | Bad C e} ≤ 2 ^ ((#V).choose 2 - k.choose 2) := by
    rintro ⟨S, c⟩ he
    simp only [mem_product, mem_powersetCard, mem_univ, and_true] at he
    have hsub := pairs_mono he.1
    have hc : #(pairs S) = k.choose 2 := by rw [card_pairs, he.2]
    rw [← card_pairs V, ← hc]
    cases c
    · simpa [Bad] using card_filter_disjoint_le hsub
    · simpa [Bad] using card_filter_superset_le hsub
  have hcount : #(V.powersetCard k ×ˢ (univ : Finset Bool))
      * 2 ^ ((#V).choose 2 - k.choose 2) < (d + 1) * #(pairs V).powerset := by
    rw [card_product, card_powersetCard, card_powerset, card_pairs, card_univ, Fintype.card_bool,
      mul_comm _ 2]
    calc 2 * (#V).choose k * 2 ^ ((#V).choose 2 - k.choose 2)
        < (d + 1) * 2 ^ k.choose 2 * 2 ^ ((#V).choose 2 - k.choose 2) :=
          Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = (d + 1) * 2 ^ (#V).choose 2 := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hK]
  obtain ⟨C, -, hC⟩ := exists_card_bad_le (pairs V).powerset _ Bad hfib hcount
  exact ⟨C, hC⟩

/-- **Alteration (deletion) theorem.** For `k ≥ 1`, if `2 * C(n,k) < (d+1) * 2^C(k,2)` then
`n - d < R(k,k)`. (Truncated subtraction: the statement is also correct when `d > n`.) -/
theorem sub_lt_diagonalRamsey {n k d : ℕ} (hk : 1 ≤ k)
    (h : 2 * n.choose k < (d + 1) * 2 ^ k.choose 2) : n - d < diagonalRamsey k := by
  classical
  obtain ⟨C, hC⟩ := exists_colouring_few_bad (univ : Finset (Fin n)) (k := k) (d := d)
    (by simpa using h)
  set bad := {e ∈ (univ : Finset (Fin n)).powersetCard k ×ˢ (univ : Finset Bool) | Bad C e}
    with hbad
  have hne : ∀ e : bad, e.1.1.Nonempty := by
    rintro ⟨e, he⟩
    simp only [hbad, mem_filter, mem_product, mem_powersetCard] at he
    exact card_pos.1 (lt_of_lt_of_eq hk he.1.1.2.symm)
  -- one deleted vertex per bad event
  let del : Finset (Fin n) := bad.attach.image fun e => (hne e).choose
  have hdel : #del ≤ d := card_image_le.trans (by simpa using hC)
  have hmem : ∀ e (he : e ∈ bad), ∃ v ∈ e.1, v ∈ del := fun e he =>
    ⟨_, (hne ⟨e, he⟩).choose_spec, mem_image_of_mem _ (mem_attach _ ⟨e, he⟩)⟩
  have hcard : n - d ≤ #(univ \ del) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  refine hcard.trans_lt (card_lt_classicalRamsey (red C) (univ \ del) ?_ ?_)
  · intro S hS hcl
    obtain ⟨v, hv, hv'⟩ := hmem (S, true) (mem_filter.2
      ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcl.card_eq⟩, mem_univ _⟩,
        by simpa [Bad] using pairs_subset_of_isClique hcl.isClique⟩)
    exact (mem_sdiff.1 (hS hv)).2 hv'
  · intro S hS hcl
    obtain ⟨v, hv, hv'⟩ := hmem (S, false) (mem_filter.2
      ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcl.card_eq⟩, mem_univ _⟩,
        by simpa [Bad] using disjoint_pairs_of_isClique_compl hcl.isClique⟩)
    exact (mem_sdiff.1 (hS hv)).2 hv'

/-- **Erdős 1947, exact integer first-moment criterion.** -/
theorem lt_diagonalRamsey_of_two_mul_choose_lt {n k : ℕ} (hk : 1 ≤ k)
    (h : 2 * n.choose k < 2 ^ k.choose 2) : n < diagonalRamsey k := by
  simpa using sub_lt_diagonalRamsey (d := 0) hk (by simpa using h)

/-- **Explicit integer alteration bound**, for every `n` and every `k ≥ 1`. -/
theorem sub_div_lt_diagonalRamsey (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    n - 2 * n.choose k / 2 ^ k.choose 2 < diagonalRamsey k := by
  refine sub_lt_diagonalRamsey hk ?_
  rw [mul_comm (_ + 1)]
  exact Nat.lt_mul_div_succ _ (by positivity)

end Ramsey
