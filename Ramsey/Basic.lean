/-
The three definitions `SimpleGraph.graphRamsey`, `SimpleGraph.classicalRamsey` and
`SimpleGraph.diagonalRamsey` are copied verbatim from the Formal Conjectures repository
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`),
Copyright 2025 The Formal Conjectures Authors, Apache License 2.0.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Ramsey numbers: definitions, transport and the clique bridge
-/

namespace SimpleGraph

/-- The two-colour Ramsey number: a colouring of `K_n` is a graph `C` and its complement. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

/-- The diagonal classical Ramsey number `R(k) = R(K_k, K_k)`. -/
noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end SimpleGraph

namespace Ramsey

open SimpleGraph Finset

/-- `Arrows n s t`: every red/blue colouring of `K_n` has a red `K_s` or a blue `K_t`. -/
def Arrows (n s t : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n), ¬ C.CliqueFree s ∨ ¬ Cᶜ.CliqueFree t

/-- The Formal Conjectures Ramsey number is the least `n` with `Arrows n s t`. -/
theorem classicalRamsey_eq_sInf (s t : ℕ) :
    classicalRamsey s t = sInf {n | Arrows n s t} := by
  simp only [classicalRamsey, graphRamsey, Arrows, not_cliqueFree_iff_top_isContained]

/-- Transport: `Arrows n s t` finds monochromatic cliques inside any vertex set of size `≥ n`
of any coloured complete graph. -/
theorem Arrows.exists_subset {n s t : ℕ} (h : Arrows n s t) {α : Type*} (G : SimpleGraph α)
    (V : Finset α) (hV : n ≤ #V) :
    (∃ S ⊆ V, G.IsNClique s S) ∨ (∃ S ⊆ V, Gᶜ.IsNClique t S) := by
  classical
  obtain ⟨W, hWV, hW⟩ := exists_subset_card_eq hV
  let e : Fin n ≃ W := (W.equivFinOfCardEq hW).symm
  let f : Fin n ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ S : Finset (Fin n), S.map f ⊆ V := by
    intro S x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    exact hWV (e y).2
  rcases h (G.comap f) with h | h
  · simp only [CliqueFree, not_forall, not_not] at h
    obtain ⟨S, hS⟩ := h
    refine Or.inl ⟨S.map f, hf S, ?_⟩
    rw [isNClique_iff] at hS ⊢
    refine ⟨?_, by simpa using hS.2⟩
    rintro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hS.1 ha hb (fun h => hxy (h ▸ rfl))
  · simp only [CliqueFree, not_forall, not_not] at h
    obtain ⟨S, hS⟩ := h
    refine Or.inr ⟨S.map f, hf S, ?_⟩
    rw [isNClique_iff] at hS ⊢
    refine ⟨?_, by simpa using hS.2⟩
    rintro x hx y hy hxy
    simp only [coe_map, Set.mem_image, mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have := hS.1 ha hb (fun h => hxy (h ▸ rfl))
    rw [compl_adj] at this ⊢
    exact ⟨hxy, this.2⟩

/-- `Arrows` is monotone in the number of vertices. -/
theorem Arrows.mono {n m s t : ℕ} (h : Arrows n s t) (hnm : n ≤ m) : Arrows m s t := by
  intro C
  rcases h.exists_subset C univ (by simpa using hnm) with ⟨S, -, hS⟩ | ⟨S, -, hS⟩
  · exact Or.inl hS.not_cliqueFree
  · exact Or.inr hS.not_cliqueFree

/-- `Arrows` is antitone in the clique sizes. -/
theorem Arrows.anti {n s t s' t' : ℕ} (h : Arrows n s t) (hs : s' ≤ s) (ht : t' ≤ t) :
    Arrows n s' t' := fun C =>
  (h C).imp (fun h' hc => h' (hc.mono hs)) (fun h' hc => h' (hc.mono ht))

/-- `Arrows` is symmetric in the two colours. -/
theorem Arrows.symm {n s t : ℕ} (h : Arrows n s t) : Arrows n t s := by
  intro C
  simpa using (h Cᶜ).symm

/-! ### The Erdős–Szekeres recurrence -/

/-- Adding a vertex joined to every vertex of a clique gives a larger clique. -/
theorem isNClique_insert_of_adj {α : Type*} [DecidableEq α] {G : SimpleGraph α} {S : Finset α}
    {k : ℕ} (hS : G.IsNClique k S) {v : α} (hv : ∀ u ∈ S, G.Adj v u) :
    G.IsNClique (k + 1) (insert v S) := hS.insert hv

/-- The Erdős–Szekeres recurrence. -/
theorem Arrows.step {a b s t : ℕ} (ha : Arrows a s (t + 1)) (hb : Arrows b (s + 1) t)
    (hpos : 0 < a + b) : Arrows (a + b) (s + 1) (t + 1) := by
  classical
  intro C
  let v : Fin (a + b) := ⟨0, hpos⟩
  have hsplit : #(univ.filter (C.Adj v)) + #(univ.filter (Cᶜ.Adj v)) = a + b - 1 := by
    rw [← card_union_of_disjoint]
    · have : univ.filter (C.Adj v) ∪ univ.filter (Cᶜ.Adj v) = univ.erase v := by
        ext u
        simp only [mem_union, mem_filter, mem_univ, true_and, compl_adj, mem_erase, and_true]
        constructor
        · rintro (h | h)
          · exact h.ne'
          · exact h.1.symm
        · intro h
          by_cases hc : C.Adj v u
          · exact Or.inl hc
          · exact Or.inr ⟨h.symm, hc⟩
      rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · rw [disjoint_filter]
      intro u _ h h'
      exact (compl_adj _ _ _ |>.1 h').2 h
  by_cases h : a ≤ #(univ.filter (C.Adj v))
  · rcases ha.exists_subset C _ h with ⟨S, hS, hc⟩ | ⟨S, -, hc⟩
    · exact Or.inl (isNClique_insert_of_adj hc
        fun u hu => (mem_filter.1 (hS hu)).2).not_cliqueFree
    · exact Or.inr hc.not_cliqueFree
  · rcases hb.exists_subset C (univ.filter (Cᶜ.Adj v)) (by omega) with ⟨S, -, hc⟩ | ⟨S, hS, hc⟩
    · exact Or.inl hc.not_cliqueFree
    · exact Or.inr (isNClique_insert_of_adj hc
        fun u hu => (mem_filter.1 (hS hu)).2).not_cliqueFree

theorem arrows_one_left (t : ℕ) : Arrows 1 1 t := by
  intro C
  exact Or.inl (IsNClique.not_cliqueFree (s := {0}) (by simp))

/-- The binomial bound in arrow form. -/
theorem arrows_choose (s t : ℕ) : Arrows ((s + t).choose s) (s + 1) (t + 1) := by
  induction s generalizing t with
  | zero => simpa using arrows_one_left (t + 1)
  | succ s ihs =>
    induction t with
    | zero => simpa using (arrows_one_left (s + 2)).symm
    | succ t iht =>
      have h := (ihs (t + 1)).step iht
        (Nat.add_pos_left (Nat.choose_pos (by omega)) _)
      have e : (s + 1 + (t + 1)).choose (s + 1)
          = (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by ring, Nat.choose_succ_succ,
          show s + (t + 1) = s + 1 + t by ring]
      rw [e]; exact h

/-- Finite Ramsey theorem: some `n` arrows `(s, t)`. -/
theorem exists_arrows (s t : ℕ) : ∃ n, Arrows n s t :=
  ⟨_, (arrows_choose s t).anti (Nat.le_succ s) (Nat.le_succ t)⟩

/-! ### Consequences for the Ramsey number -/

theorem arrows_classicalRamsey (s t : ℕ) : Arrows (classicalRamsey s t) s t := by
  rw [classicalRamsey_eq_sInf]
  exact Nat.sInf_mem (s := {n | Arrows n s t}) (exists_arrows s t)

/-- Exact bridge: upper bounds on the Ramsey number are arrow statements. -/
theorem classicalRamsey_le_iff {n s t : ℕ} : classicalRamsey s t ≤ n ↔ Arrows n s t := by
  refine ⟨fun h => (arrows_classicalRamsey s t).mono h, fun h => ?_⟩
  rw [classicalRamsey_eq_sInf]
  exact Nat.sInf_le h

/-- Exact bridge: lower bounds on the Ramsey number are failures of the arrow statement. -/
theorem lt_classicalRamsey_iff {n s t : ℕ} : n < classicalRamsey s t ↔ ¬ Arrows n s t := by
  rw [← classicalRamsey_le_iff, not_le]

/-- A single coloured complete graph without the forbidden cliques bounds `R(s,t)` from below. -/
theorem card_lt_classicalRamsey {α : Type*} {s t : ℕ} (G : SimpleGraph α) (V : Finset α)
    (hs : ∀ S ⊆ V, ¬ G.IsNClique s S) (ht : ∀ S ⊆ V, ¬ Gᶜ.IsNClique t S) :
    #V < classicalRamsey s t := by
  rw [lt_classicalRamsey_iff]
  intro h
  rcases h.exists_subset G V le_rfl with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩
  · exact hs S hS hc
  · exact ht S hS hc

theorem classicalRamsey_comm (s t : ℕ) : classicalRamsey s t = classicalRamsey t s :=
  le_antisymm (classicalRamsey_le_iff.2 (arrows_classicalRamsey t s).symm)
    (classicalRamsey_le_iff.2 (arrows_classicalRamsey s t).symm)

theorem classicalRamsey_mono {s t s' t' : ℕ} (hs : s ≤ s') (ht : t ≤ t') :
    classicalRamsey s t ≤ classicalRamsey s' t' :=
  classicalRamsey_le_iff.2 ((arrows_classicalRamsey s' t').anti hs ht)

theorem diagonalRamsey_mono : Monotone diagonalRamsey :=
  fun _ _ h => classicalRamsey_mono h h

/-- `k ≤ R(k,k)`. -/
theorem le_diagonalRamsey (k : ℕ) : k ≤ diagonalRamsey k := by
  rcases arrows_classicalRamsey k k ⊥ with h | h <;>
  · simp only [CliqueFree, not_forall, not_not] at h
    obtain ⟨S, hS⟩ := h
    have := card_le_univ S
    rw [hS.card_eq, Fintype.card_fin] at this
    exact this

theorem classicalRamsey_pos {s t : ℕ} (hs : 0 < s) (ht : 0 < t) : 0 < classicalRamsey s t := by
  rw [lt_classicalRamsey_iff]
  intro h
  rcases h ⊥ with h | h
  · exact h (cliqueFree_of_card_lt (by simpa using hs))
  · exact h (cliqueFree_of_card_lt (by simpa using ht))

/-- Recurrence `R(s+1,t+1) ≤ R(s,t+1) + R(s+1,t)`. The hypothesis excludes only `s = t = 0`,
where the inequality is false (`R(1,1) = 1` while `R(0,1) = R(1,0) = 0`). -/
theorem classicalRamsey_succ_succ_le {s t : ℕ} (h : 0 < s + t) :
    classicalRamsey (s + 1) (t + 1) ≤ classicalRamsey s (t + 1) + classicalRamsey (s + 1) t := by
  have hpos : 0 < classicalRamsey s (t + 1) + classicalRamsey (s + 1) t := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Nat.add_pos_right _ (classicalRamsey_pos (Nat.succ_pos _) (by omega))
    · exact Nat.add_pos_left (classicalRamsey_pos hs (Nat.succ_pos _)) _
  exact classicalRamsey_le_iff.2
    ((arrows_classicalRamsey s (t + 1)).step (arrows_classicalRamsey (s + 1) t) hpos)

/-- Erdős–Szekeres: `R(s,t) ≤ C(s+t-2, s-1)` for `s,t ≥ 1`. -/
theorem classicalRamsey_le_choose {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    classicalRamsey s t ≤ (s + t - 2).choose (s - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have := classicalRamsey_le_iff.2 (arrows_choose s t)
  rwa [show s + 1 + (t + 1) - 2 = s + t by omega, Nat.add_sub_cancel]

/-- Diagonal form: `R(k+1) ≤ centralBinom k = ∑ i ≤ k, C(k,i)^2`. -/
theorem diagonalRamsey_succ_le_centralBinom (k : ℕ) :
    diagonalRamsey (k + 1) ≤ k.centralBinom := by
  have := classicalRamsey_le_iff.2 (arrows_choose k k)
  rwa [← two_mul] at this

theorem diagonalRamsey_succ_le_sum_sq (k : ℕ) :
    diagonalRamsey (k + 1) ≤ ∑ i ∈ range (k + 1), k.choose i ^ 2 := by
  rw [Nat.sum_range_choose_sq]
  exact diagonalRamsey_succ_le_centralBinom k

theorem diagonalRamsey_succ_le_four_pow (k : ℕ) : diagonalRamsey (k + 1) ≤ 4 ^ k :=
  (diagonalRamsey_succ_le_centralBinom k).trans (Nat.centralBinom_le_four_pow k)

end Ramsey
