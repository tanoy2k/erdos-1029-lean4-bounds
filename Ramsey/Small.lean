import Ramsey.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact small values: `R(3,3) = 6`, `R(3,4) = 9`, `R(4,4) = 18`
-/

namespace Ramsey

open SimpleGraph Finset

/-! ### Lower bounds from circulant graphs -/

/-- The circulant graph on `Fin n` with (symmetric) difference set `Q`. -/
def circ (n : ℕ) [NeZero n] (Q : Finset (Fin n)) : SimpleGraph (Fin n) :=
  fromRel fun a b => a - b ∈ Q

instance (n : ℕ) [NeZero n] (Q : Finset (Fin n)) : DecidableRel (circ n Q).Adj := by
  unfold circ; infer_instance

/-- A translation-invariant graph has no `K_{k+1}` once there is no `K_k` in the
neighbourhood of `0`. -/
theorem cliqueFree_succ_of_zero {n k : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (htr : ∀ a b c : Fin n, G.Adj a b → G.Adj (a - c) (b - c))
    (h0 : ∀ S : Finset (Fin n), (∀ u ∈ S, G.Adj 0 u) → ¬ G.IsNClique k S) :
    G.CliqueFree (k + 1) := by
  classical
  intro T hT
  obtain ⟨v, hv⟩ : T.Nonempty := card_pos.1 (by rw [hT.card_eq]; omega)
  have hinj : Function.Injective fun x : Fin n => x - v := sub_left_injective
  refine h0 ((T.erase v).image fun x => x - v) ?_ ?_
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    rw [mem_erase] at hx
    simpa using htr v x v (hT.isClique hv hx.2 hx.1.symm)
  · rw [isNClique_iff]
    constructor
    · intro x hx y hy hxy
      simp only [coe_image, Set.mem_image, mem_coe, mem_erase] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact htr a b v (hT.isClique ha.2 hb.2 fun h => hxy (h ▸ rfl))
    · rw [card_image_of_injective _ hinj, card_erase_of_mem hv, hT.card_eq, Nat.add_sub_cancel]

theorem not_isNClique_two {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop}
    (h : ∀ a, P a → ∀ b, P b → ¬ G.Adj a b) (S : Finset (Fin n)) (hS : ∀ u ∈ S, P u) :
    ¬ G.IsNClique 2 S := by
  classical
  intro hc
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc.card_eq
  exact h a (hS a (by simp)) b (hS b (by simp)) (hc.isClique (by simp) (by simp) hab)

theorem not_isNClique_three {n : ℕ} {G : SimpleGraph (Fin n)} {P : Fin n → Prop}
    (h : ∀ a, P a → ∀ b, P b → G.Adj a b → ∀ c, P c → G.Adj a c → ¬ G.Adj b c)
    (S : Finset (Fin n)) (hS : ∀ u ∈ S, P u) : ¬ G.IsNClique 3 S := by
  classical
  intro hc
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hc.card_eq
  exact h a (hS a (by simp)) b (hS b (by simp)) (hc.isClique (by simp) (by simp) hab)
    c (hS c (by simp)) (hc.isClique (by simp) (by simp) hac)
    (hc.isClique (by simp) (by simp) hbc)

theorem circ_translate {n : ℕ} [NeZero n] (Q : Finset (Fin n)) (a b c : Fin n)
    (h : (circ n Q).Adj a b) : (circ n Q).Adj (a - c) (b - c) := by
  simpa [circ, fromRel_adj, sub_sub_sub_cancel_right] using h

theorem circ_compl_translate {n : ℕ} [NeZero n] (Q : Finset (Fin n)) (a b c : Fin n)
    (h : (circ n Q)ᶜ.Adj a b) : (circ n Q)ᶜ.Adj (a - c) (b - c) := by
  simpa [circ, fromRel_adj, sub_sub_sub_cancel_right] using h

theorem lt_of_cliqueFree {n s t : ℕ} (G : SimpleGraph (Fin n)) (h : G.CliqueFree s)
    (h' : Gᶜ.CliqueFree t) : n < classicalRamsey s t :=
  lt_classicalRamsey_iff.2 fun H => (H G).elim (· h) (· h')

/-- The pentagon gives `R(3,3) > 5`. -/
theorem five_lt : 5 < classicalRamsey 3 3 := by
  refine lt_of_cliqueFree (circ 5 {1, 4}) ?_ ?_
  · exact cliqueFree_succ_of_zero _ (circ_translate _) (not_isNClique_two (by decide))
  · exact cliqueFree_succ_of_zero _ (circ_compl_translate _) (not_isNClique_two (by decide))

/-- The circulant graph `C₈(1,4)` gives `R(3,4) > 8`. -/
theorem eight_lt : 8 < classicalRamsey 3 4 := by
  refine lt_of_cliqueFree (circ 8 {1, 4, 7}) ?_ ?_
  · exact cliqueFree_succ_of_zero _ (circ_translate _) (not_isNClique_two (by decide))
  · exact cliqueFree_succ_of_zero _ (circ_compl_translate _) (not_isNClique_three (by decide))

set_option maxRecDepth 4000 in
/-- The Paley graph on 17 vertices gives `R(4,4) > 17`. -/
theorem seventeen_lt : 17 < classicalRamsey 4 4 := by
  refine lt_of_cliqueFree (circ 17 {1, 2, 4, 8, 9, 13, 15, 16}) ?_ ?_
  · exact cliqueFree_succ_of_zero _ (circ_translate _) (not_isNClique_three (by decide))
  · exact cliqueFree_succ_of_zero _ (circ_compl_translate _) (not_isNClique_three (by decide))

/-! ### Upper bounds -/

theorem arrows_two (t : ℕ) : Arrows (t + 1) 2 (t + 1) := by
  simpa [add_comm] using arrows_choose 1 t

theorem arrows_six : Arrows 6 3 3 :=
  (arrows_two 2).step (arrows_two 2).symm (by norm_num)

/-- **`R(3,3) = 6`.** -/
theorem classicalRamsey_three_three : classicalRamsey 3 3 = 6 :=
  le_antisymm (classicalRamsey_le_iff.2 arrows_six) five_lt

/-- Parity improvement: `R(3,4) ≤ 9`. A counterexample would be a cubic graph on 9 vertices. -/
theorem arrows_nine : Arrows 9 3 4 := by
  classical
  intro C
  by_contra hcon
  push Not at hcon
  obtain ⟨h3, h4⟩ := hcon
  have hdeg : ∀ v, C.degree v = 3 := by
    intro v
    have hsum : C.degree v + Cᶜ.degree v = 8 := by
      have h1 := C.degree_compl v
      have h2 := C.degree_lt_card_verts v
      rw [Fintype.card_fin] at h1 h2
      omega
    have hle : C.degree v ≤ 3 := by
      by_contra hlt
      push Not at hlt
      rcases (arrows_two 3).exists_subset C (C.neighborFinset v) hlt with
        ⟨S, hS, hc⟩ | ⟨S, -, hc⟩
      · exact h3 _ (isNClique_insert_of_adj hc fun u hu => by simpa using hS hu)
      · exact h4 _ hc
    have hge : Cᶜ.degree v ≤ 5 := by
      by_contra hlt
      push Not at hlt
      rcases arrows_six.exists_subset C (Cᶜ.neighborFinset v) hlt with
        ⟨S, -, hc⟩ | ⟨S, hS, hc⟩
      · exact h3 _ hc
      · exact h4 _ (isNClique_insert_of_adj hc fun u hu => by
          simpa only [mem_neighborFinset] using hS hu)
    omega
  have := C.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- **`R(3,4) = 9`.** -/
theorem classicalRamsey_three_four : classicalRamsey 3 4 = 9 :=
  le_antisymm (classicalRamsey_le_iff.2 arrows_nine) eight_lt

/-- **`R(4,4) = 18`.** -/
theorem classicalRamsey_four_four : classicalRamsey 4 4 = 18 :=
  le_antisymm (classicalRamsey_le_iff.2 (arrows_nine.step arrows_nine.symm (by norm_num)))
    seventeen_lt

theorem diagonalRamsey_three : diagonalRamsey 3 = 6 := classicalRamsey_three_three

theorem diagonalRamsey_four : diagonalRamsey 4 = 18 := classicalRamsey_four_four

end Ramsey
