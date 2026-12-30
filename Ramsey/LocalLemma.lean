import Ramsey.Asymptotic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A finite counting local lemma and Spencer's lower bound

A symmetric Lovász local lemma stated with cardinalities of finite sets of outcomes, its
specialisation to monochromatic `k`-sets, and the resulting eventual lower bound
`R(k) > c * k * 2^(k/2)` for every `c < √2 / e`.
-/

namespace Ramsey

open SimpleGraph Finset

/-! ### The counting local lemma -/

section LocalLemma

variable {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]

/-- The outcomes in `U` that avoid every event indexed by `S`. -/
def avoid (U : Finset Ω) (E : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  {ω ∈ U | ∀ i ∈ S, ω ∉ E i}

omit [DecidableEq ι] in
theorem mem_avoid {U : Finset Ω} {E : ι → Finset Ω} {S : Finset ι} {ω : Ω} :
    ω ∈ avoid U E S ↔ ω ∈ U ∧ ∀ i ∈ S, ω ∉ E i := by
  simp only [avoid, mem_filter]

omit [DecidableEq ι] in
theorem avoid_anti (U : Finset Ω) (E : ι → Finset Ω) {S T : Finset ι} (h : S ⊆ T) :
    avoid U E T ⊆ avoid U E S := by
  intro ω hω
  rw [avoid, mem_filter] at hω ⊢
  exact ⟨hω.1, fun i hi => hω.2 i (h hi)⟩

theorem card_avoid_insert (U : Finset Ω) (E : ι → Finset Ω) (i : ι) (S : Finset ι) :
    #(avoid U E (insert i S)) + #(avoid U E S ∩ E i) = #(avoid U E S) := by
  have : avoid U E (insert i S) = avoid U E S \ E i := by
    ext ω
    simp only [avoid, mem_filter, mem_sdiff, mem_insert, forall_eq_or_imp]
    tauto
  rw [this, card_sdiff_add_card_inter]

/-- Telescoping: inserting the events of `N` one at a time loses at most a fraction
`#N * x` of the outcomes avoiding `T`. -/
theorem mul_card_avoid_le_union (U : Finset Ω) (E : ι → Finset Ω) {x : ℝ} (hx : 0 ≤ x)
    (T N : Finset ι) (hTN : Disjoint T N)
    (h : ∀ j ∈ N, ∀ R ⊆ T ∪ N, j ∉ R → (#(avoid U E R ∩ E j) : ℝ) ≤ x * #(avoid U E R)) :
    (1 - #N * x) * (#(avoid U E T) : ℝ) ≤ #(avoid U E (T ∪ N)) := by
  induction N using Finset.induction_on with
  | empty => simp
  | insert j N hj ih =>
    rw [disjoint_insert_right] at hTN
    have hsub : T ∪ N ⊆ T ∪ insert j N := union_subset_union_right (subset_insert _ _)
    have h1 := ih hTN.2 fun i hi R hR => h i (mem_insert_of_mem hi) R (hR.trans hsub)
    have h2 := h j (mem_insert_self _ _) (T ∪ N) hsub (by simp [hTN.1, hj])
    have h3 : (#(avoid U E (insert j (T ∪ N))) : ℝ) + #(avoid U E (T ∪ N) ∩ E j)
        = #(avoid U E (T ∪ N)) := by exact_mod_cast card_avoid_insert U E j (T ∪ N)
    have h4 : (#(avoid U E (T ∪ N)) : ℝ) ≤ #(avoid U E T) := by
      exact_mod_cast card_le_card (avoid_anti U E subset_union_left)
    have h5 := mul_le_mul_of_nonneg_left h4 hx
    rw [union_insert, card_insert_of_notMem hj]
    push_cast
    linarith

/-- **Counting local lemma, conditional form.** `I` is the finite set of events, `Γ i` the
dependency neighbourhood of `i`. The hypothesis `hp` is a one-sided independence condition from
whole collections of non-neighbours. -/
theorem card_avoid_inter_le (U : Finset Ω) (E : ι → Finset Ω) (I : Finset ι)
    (Γ : ι → Finset ι) {D : ℕ} {p x : ℝ} (hx : 0 ≤ x)
    (hΓ : ∀ i ∈ I, #(Γ i) ≤ D) (hpx : p ≤ x * (1 - D * x))
    (hp : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      (#(avoid U E T ∩ E i) : ℝ) ≤ p * #(avoid U E T))
    (S : Finset ι) : S ⊆ I → ∀ i ∈ I, i ∉ S →
      (#(avoid U E S ∩ E i) : ℝ) ≤ x * #(avoid U E S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS i hi hiS
    have hTS : S \ Γ i ⊆ S := sdiff_subset
    have hU : S \ Γ i ∪ S ∩ Γ i = S := sdiff_union_inter S (Γ i)
    have hN : (#(S ∩ Γ i) : ℝ) ≤ D := by
      exact_mod_cast (card_le_card inter_subset_right).trans (hΓ i hi)
    have h1 := hp i hi (S \ Γ i) (hTS.trans hS) (fun h => hiS (hTS h)) sdiff_disjoint
    have h2 : (#(avoid U E S ∩ E i) : ℝ) ≤ #(avoid U E (S \ Γ i) ∩ E i) := by
      exact_mod_cast card_le_card (inter_subset_inter_right (avoid_anti U E hTS))
    have h3 := mul_card_avoid_le_union U E hx (S \ Γ i) (S ∩ Γ i)
      (disjoint_sdiff_inter S (Γ i)) (by
        intro j hj R hR hjR
        rw [hU] at hR
        have hjS := (mem_inter.1 hj).1
        exact ih R (hR.ssubset_of_mem_notMem hjS hjR) (hR.trans hS) j (hS hjS) hjR)
    rw [hU] at h3
    have ha : (0 : ℝ) ≤ #(avoid U E (S \ Γ i)) := Nat.cast_nonneg _
    calc (#(avoid U E S ∩ E i) : ℝ) ≤ p * #(avoid U E (S \ Γ i)) := h2.trans h1
      _ ≤ x * (1 - D * x) * #(avoid U E (S \ Γ i)) := mul_le_mul_of_nonneg_right hpx ha
      _ ≤ x * (1 - #(S ∩ Γ i) * x) * #(avoid U E (S \ Γ i)) := by gcongr
      _ = x * ((1 - #(S ∩ Γ i) * x) * #(avoid U E (S \ Γ i))) := by ring
      _ ≤ x * #(avoid U E S) := mul_le_mul_of_nonneg_left h3 hx

/-- **Counting local lemma.** Some outcome avoids all the events, however many there are. -/
theorem avoid_nonempty (U : Finset Ω) (hU : U.Nonempty) (E : ι → Finset Ω) (I : Finset ι)
    (Γ : ι → Finset ι) {D : ℕ} {p x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hΓ : ∀ i ∈ I, #(Γ i) ≤ D) (hpx : p ≤ x * (1 - D * x))
    (hp : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      (#(avoid U E T ∩ E i) : ℝ) ≤ p * #(avoid U E T)) :
    (avoid U E I).Nonempty := by
  suffices h : ∀ S ⊆ I, (0 : ℝ) < #(avoid U E S) by
    exact card_pos.1 (by exact_mod_cast h I Subset.rfl)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have : avoid U E ∅ = U := by simp [avoid]
    rw [this]
    exact_mod_cast card_pos.2 hU
  | insert i S hi ih =>
    intro hS
    have hS' := (subset_insert i S).trans hS
    have h1 := ih hS'
    have h2 := card_avoid_inter_le U E I Γ hx hΓ hpx hp S hS' i (hS (mem_insert_self _ _)) hi
    have h3 : (#(avoid U E (insert i S)) : ℝ) + #(avoid U E S ∩ E i) = #(avoid U E S) := by
      exact_mod_cast card_avoid_insert U E i S
    have := mul_pos (sub_pos.2 hx1) h1
    linarith

/-- **Symmetric form** with the numerical condition `4 D p ≤ 1`, `D ≥ 1`. -/
theorem avoid_nonempty_of_four_mul_le (U : Finset Ω) (hU : U.Nonempty) (E : ι → Finset Ω)
    (I : Finset ι) (Γ : ι → Finset ι) {D : ℕ} {p : ℝ} (hD : 1 ≤ D)
    (hΓ : ∀ i ∈ I, #(Γ i) ≤ D) (h4 : 4 * D * p ≤ 1)
    (hp : ∀ i ∈ I, ∀ T ⊆ I, i ∉ T → Disjoint T (Γ i) →
      (#(avoid U E T ∩ E i) : ℝ) ≤ p * #(avoid U E T)) :
    (avoid U E I).Nonempty := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hx1 : 1 / (2 * (D : ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  refine avoid_nonempty U hU E I Γ (x := 1 / (2 * (D : ℝ))) (by positivity) hx1 hΓ ?_ hp
  have e : 1 / (2 * (D : ℝ)) * (1 - D * (1 / (2 * (D : ℝ)))) = 1 / (4 * D) := by
    field_simp; norm_num
  rw [e, le_div_iff₀ (by linarith)]
  linarith

end LocalLemma

/-! ### Independence of a monochromatic set from edge-disjoint sets -/

section Independence
variable {ε : Type*} [DecidableEq ε]

/-- If `A` is invariant under recolouring inside `F`, at most a `2^(-|F|)` fraction of `A`
contains `F`. -/
theorem card_superset_mul_le (A : Finset (Finset ε)) (F : Finset ε)
    (hA : ∀ C ∈ A, ∀ X ⊆ F, C \ X ∈ A) :
    #{C ∈ A | F ⊆ C} * 2 ^ #F ≤ #A := by
  rw [← card_powerset, ← card_product]
  refine card_le_card_of_injOn (fun q => q.1 \ q.2) ?_ ?_
  · rintro ⟨C, X⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at h
    exact hA C h.1.1 X h.2
  · rintro ⟨C, X⟩ h ⟨C', X'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at h h' heq
    obtain ⟨⟨-, hC⟩, hX⟩ := h
    obtain ⟨⟨-, hC'⟩, hX'⟩ := h'
    have key : ∀ e, (e ∈ C ∧ e ∉ X) ↔ (e ∈ C' ∧ e ∉ X') := fun e => by
      simpa only [mem_sdiff] using Finset.ext_iff.1 heq e
    refine Prod.ext ?_ ?_ <;> ext e <;>
    · have := key e
      have := @hC e; have := @hC' e; have := @hX e; have := @hX' e
      simp only
      tauto

/-- If `A` is invariant under recolouring inside `F`, at most a `2^(-|F|)` fraction of `A`
is disjoint from `F`. -/
theorem card_disjoint_mul_le (A : Finset (Finset ε)) (F : Finset ε)
    (hA : ∀ C ∈ A, ∀ X ⊆ F, C ∪ X ∈ A) :
    #{C ∈ A | Disjoint F C} * 2 ^ #F ≤ #A := by
  rw [← card_powerset, ← card_product]
  refine card_le_card_of_injOn (fun q => q.1 ∪ q.2) ?_ ?_
  · rintro ⟨C, X⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at h
    exact hA C h.1.1 X h.2
  · rintro ⟨C, X⟩ h ⟨C', X'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at h h' heq
    obtain ⟨⟨-, hC⟩, hX⟩ := h
    obtain ⟨⟨-, hC'⟩, hX'⟩ := h'
    rw [Finset.disjoint_left] at hC hC'
    have key : ∀ e, (e ∈ C ∨ e ∈ X) ↔ (e ∈ C' ∨ e ∈ X') := fun e => by
      simpa only [mem_union] using Finset.ext_iff.1 heq e
    refine Prod.ext ?_ ?_ <;> ext e <;>
    · have := key e
      have := @hC e; have := @hC' e; have := @hX e; have := @hX' e
      simp only
      tauto

end Independence

section Mono
variable {α : Type*} [DecidableEq α]

/-- The colourings of `K_V` in which `S` is monochromatic. -/
def monoEvent (V S : Finset α) : Finset (Finset (Sym2 α)) :=
  {C ∈ (pairs V).powerset | pairs S ⊆ C ∨ Disjoint (pairs S) C}

/-- The `k`-subsets of `V` sharing at least one edge with `S`. -/
def edgeNeighbours (V : Finset α) (k : ℕ) (S : Finset α) : Finset (Finset α) :=
  {S' ∈ V.powersetCard k | ¬ Disjoint (pairs S) (pairs S')}

omit [DecidableEq α] in
/-- Changing colours only on edges outside `P` does not affect whether `P` is monochromatic. -/
theorem mono_congr {P C C' : Finset (Sym2 α)} (h : ∀ e ∈ P, e ∈ C ↔ e ∈ C') :
    (P ⊆ C ∨ Disjoint P C) ↔ (P ⊆ C' ∨ Disjoint P C') := by
  have h1 : P ⊆ C ↔ P ⊆ C' := forall₂_congr h
  have h2 : Disjoint P C ↔ Disjoint P C' := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    exact forall₂_congr fun e he => not_congr (h e he)
  rw [h1, h2]

/-- Recolouring inside `pairs S` preserves avoidance of events edge-disjoint from `S`. -/
theorem avoid_recolour {V S : Finset α} {T : Finset (Finset α)}
    (hT : ∀ S' ∈ T, Disjoint (pairs S) (pairs S')) {C C' : Finset (Sym2 α)}
    (hC : C ∈ avoid (pairs V).powerset (monoEvent V) T) (hC' : C' ⊆ pairs V)
    (h : ∀ e ∉ pairs S, e ∈ C ↔ e ∈ C') :
    C' ∈ avoid (pairs V).powerset (monoEvent V) T := by
  simp only [avoid, monoEvent, mem_filter, mem_powerset, not_and] at hC ⊢
  refine ⟨hC', fun S' hS' _ hmono => hC.2 S' hS' hC.1 ?_⟩
  exact (mono_congr fun e he => h e (Finset.disjoint_right.1 (hT S' hS') he)).2 hmono

/-- Collection-level independence: conditioned on avoiding any family of edge-disjoint events,
`S` is monochromatic with proportion at most `2 / 2^C(|S|,2)`. -/
theorem card_avoid_inter_monoEvent_mul_le {V S : Finset α} (hS : S ⊆ V) {T : Finset (Finset α)}
    (hT : ∀ S' ∈ T, Disjoint (pairs S) (pairs S')) :
    #(avoid (pairs V).powerset (monoEvent V) T ∩ monoEvent V S) * 2 ^ (#S).choose 2
      ≤ 2 * #(avoid (pairs V).powerset (monoEvent V) T) := by
  set A := avoid (pairs V).powerset (monoEvent V) T with hA
  have hsub : ∀ C ∈ A, C ⊆ pairs V := fun C hC => by
    rw [hA, avoid, mem_filter, mem_powerset] at hC; exact hC.1
  have h1 := card_superset_mul_le A (pairs S) fun C hC X hX =>
    avoid_recolour hT hC (sdiff_subset.trans (hsub C hC)) fun e he => by
      simp only [mem_sdiff]; have := @hX e; tauto
  have h2 := card_disjoint_mul_le A (pairs S) fun C hC X hX =>
    avoid_recolour hT hC (union_subset (hsub C hC) (hX.trans (pairs_mono hS))) fun e he => by
      simp only [mem_union]; have := @hX e; tauto
  have h3 : A ∩ monoEvent V S ⊆ {C ∈ A | pairs S ⊆ C} ∪ {C ∈ A | Disjoint (pairs S) C} := by
    intro C hC
    simp only [monoEvent, mem_inter, mem_filter, mem_union] at hC ⊢
    tauto
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  rw [← card_pairs S]
  calc _ ≤ (#{C ∈ A | pairs S ⊆ C} + #{C ∈ A | Disjoint (pairs S) C}) * 2 ^ #(pairs S) :=
        Nat.mul_le_mul_right _ h4
    _ ≤ _ := by rw [add_mul]; omega

/-- At most `C(|V|-2, k-2)` of the `k`-subsets of `V` contain a given edge. -/
theorem card_filter_mem_pairs_le {V : Finset α} {k : ℕ} {e : Sym2 α} (he : e ∈ pairs V) :
    #{S' ∈ V.powersetCard k | e ∈ pairs S'} ≤ (#V - 2).choose (k - 2) := by
  simp only [pairs, mem_image, mem_offDiag, Prod.exists] at he
  obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := he
  have hP : ({a, b} : Finset α) ⊆ V := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hmem : ∀ S' : Finset α, Function.uncurry Sym2.mk (a, b) ∈ pairs S' → {a, b} ⊆ S' := by
    intro S' h
    simp only [pairs, mem_image, mem_offDiag, Prod.exists, Function.uncurry] at h
    obtain ⟨c, d, ⟨hc, hd, -⟩, h⟩ := h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  rw [← card_pair hab, ← card_sdiff_of_subset hP, ← card_powersetCard]
  refine card_le_card_of_injOn (· \ {a, b}) ?_ ?_
  · intro S' h
    rw [mem_coe, mem_filter, mem_powersetCard] at h
    rw [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff h.1.1 Subset.rfl, by
      rw [card_sdiff_of_subset (hmem S' h.2), h.1.2]⟩
  · intro S' h S'' h' heq
    rw [mem_coe, mem_filter] at h h'
    simp only at heq
    rw [← sdiff_union_of_subset (hmem S' h.2), heq, sdiff_union_of_subset (hmem S'' h'.2)]

/-- The dependency neighbourhood bound `C(k,2) * C(|V|-2, k-2)`. -/
theorem card_edgeNeighbours_le {V S : Finset α} {k : ℕ} (hS : S ∈ V.powersetCard k) :
    #(edgeNeighbours V k S) ≤ k.choose 2 * (#V - 2).choose (k - 2) := by
  rw [mem_powersetCard] at hS
  have h : edgeNeighbours V k S
      ⊆ (pairs S).biUnion fun e => {S' ∈ V.powersetCard k | e ∈ pairs S'} := by
    intro S' h
    rw [edgeNeighbours, mem_filter, Finset.not_disjoint_iff] at h
    obtain ⟨h1, e, he, he'⟩ := h
    exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨h1, he'⟩⟩
  refine (card_le_card h).trans ?_
  have := card_biUnion_le_card_mul (pairs S)
    (fun e => {S' ∈ V.powersetCard k | e ∈ pairs S'}) ((#V - 2).choose (k - 2))
    fun e he => card_filter_mem_pairs_le (pairs_mono hS.1 he)
  rwa [card_pairs, hS.2] at this

end Mono

/-- **Finite local-lemma criterion for Ramsey numbers** (after Spencer 1975): for `k ≥ 2`,
`8 * C(k,2) * C(n-2,k-2) ≤ 2^C(k,2)` implies `n < R(k,k)`. -/
theorem lt_diagonalRamsey_of_local {n k : ℕ} (hk : 2 ≤ k)
    (h : 8 * (k.choose 2 * (n - 2).choose (k - 2)) ≤ 2 ^ k.choose 2) :
    n < diagonalRamsey k := by
  rcases lt_or_ge n k with hn | hn
  · exact hn.trans_le (le_diagonalRamsey k)
  set V : Finset (Fin n) := univ with hV
  have hVc : #V = n := by simp [hV]
  have hD : 1 ≤ k.choose 2 * (n - 2).choose (k - 2) :=
    Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos (by omega))
  obtain ⟨C, hC⟩ := avoid_nonempty_of_four_mul_le (pairs V).powerset ⟨∅, by simp⟩ (monoEvent V)
    (V.powersetCard k) (edgeNeighbours V k) (p := 2 / 2 ^ k.choose 2) hD
    (fun S hS => by simpa only [hVc] using card_edgeNeighbours_le hS)
    (by
      rw [mul_div_assoc', div_le_one (by positivity)]
      have : (8 * (k.choose 2 * (n - 2).choose (k - 2) : ℕ) : ℝ) ≤ 2 ^ k.choose 2 := by
        exact_mod_cast h
      linarith)
    (by
      intro S hS T hT _ hdis
      have hS' := mem_powersetCard.1 hS
      have := card_avoid_inter_monoEvent_mul_le hS'.1 (T := T) fun S' hS'' => by
        by_contra hnd
        exact Finset.disjoint_left.1 hdis hS''
          (by rw [edgeNeighbours, mem_filter]; exact ⟨hT hS'', hnd⟩)
      rw [hS'.2] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact_mod_cast this)
  rw [mem_avoid] at hC
  have hno : ∀ S : Finset (Fin n), #S = k → ¬ (pairs S ⊆ C ∨ Disjoint (pairs S) C) :=
    fun S hS hm => hC.2 S (mem_powersetCard.2 ⟨subset_univ _, hS⟩) (mem_filter.2 ⟨hC.1, hm⟩)
  have := card_lt_classicalRamsey (red C) V
    (fun S _ hc => hno S hc.card_eq (Or.inl (pairs_subset_of_isClique hc.isClique)))
    (fun S _ hc => hno S hc.card_eq (Or.inr (disjoint_pairs_of_isClique_compl hc.isClique)))
  rwa [hVc] at this

/-! ### The constant `√2 / e` -/

open Real Filter

theorem sqrt_two_pow_mul (m : ℕ) :
    (√2 * (2 : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2)) ^ m * 2 = 2 ^ (m + 2).choose 2 := by
  have h1 : √2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := sqrt_eq_rpow 2
  rw [h1, ← rpow_add (by norm_num), ← rpow_mul_natCast (by norm_num),
    ← rpow_natCast 2 ((m + 2).choose 2), Nat.cast_choose_two ℝ (m + 2)]
  rw [← rpow_add_one (by norm_num)]
  congr 1
  push_cast
  ring

/-- Explicit local-lemma bound: if `2 e² k² a^k ≤ a²` then `R(k) > a (√2/e) k 2^(k/2)`. -/
theorem local_lt_diagonalRamsey {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a)
    (h : 2 * exp 1 ^ 2 * (k : ℝ) ^ 2 * a ^ k ≤ a ^ 2) :
    a * (√2 / exp 1) * (k * (2 : ℝ) ^ ((k : ℝ) / 2)) < diagonalRamsey k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  set s : ℝ := (2 : ℝ) ^ (((m + 2 : ℕ) : ℝ) / 2) with hs
  set x : ℝ := a * (√2 / exp 1) * ((m + 2 : ℕ) * s) with hx
  have hspos : 0 < s := by positivity
  have hx0 : 0 ≤ x := by positivity
  have ham : 2 * exp 1 ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * a ^ m ≤ 1 := by
    rw [pow_add] at h
    have : (2 * exp 1 ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * a ^ m) * a ^ 2 ≤ 1 * a ^ 2 := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hexp : ((m + 2 : ℕ) : ℝ) ^ m / m.factorial ≤ exp 1 ^ m * exp 1 ^ 2 := by
    have := pow_div_factorial_le_exp ((m + 2 : ℕ) : ℝ) (by positivity) m
    rwa [← mul_one (((m + 2 : ℕ) : ℝ)), exp_natCast_mul, pow_add, mul_one] at this
  have hch : ((⌊x⌋₊ - 2).choose m : ℝ) ≤ a ^ m * exp 1 ^ 2 * (√2 * s) ^ m := by
    calc ((⌊x⌋₊ - 2).choose m : ℝ) ≤ (⌊x⌋₊.choose m : ℝ) := by
          exact_mod_cast Nat.choose_le_choose m (Nat.sub_le _ _)
      _ ≤ (⌊x⌋₊ : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m _
      _ ≤ x ^ m / m.factorial := by gcongr; exact Nat.floor_le hx0
      _ = a ^ m * (√2 * s) ^ m / exp 1 ^ m * (((m + 2 : ℕ) : ℝ) ^ m / m.factorial) := by
          rw [hx]; simp only [mul_pow, div_pow]; ring
      _ ≤ a ^ m * (√2 * s) ^ m / exp 1 ^ m * (exp 1 ^ m * exp 1 ^ 2) := by gcongr
      _ = _ := by field_simp
  have hk2 : 2 * ((m + 2).choose 2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_choose_two]; push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmain : 8 * (((m + 2).choose 2 : ℝ) * ((⌊x⌋₊ - 2).choose m : ℝ))
      ≤ 2 ^ (m + 2).choose 2 := by
    have hp := sqrt_two_pow_mul m
    rw [← hs] at hp
    calc 8 * (((m + 2).choose 2 : ℝ) * ((⌊x⌋₊ - 2).choose m : ℝ))
        = 4 * (2 * ((m + 2).choose 2 : ℝ)) * ((⌊x⌋₊ - 2).choose m : ℝ) := by ring
      _ ≤ 4 * ((m + 2 : ℕ) : ℝ) ^ 2 * (a ^ m * exp 1 ^ 2 * (√2 * s) ^ m) := by gcongr
      _ = (2 * exp 1 ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * a ^ m) * ((√2 * s) ^ m * 2) := by ring
      _ ≤ 1 * ((√2 * s) ^ m * 2) := by gcongr
      _ = _ := by rw [one_mul, hp]
  have hlt := lt_diagonalRamsey_of_local (n := ⌊x⌋₊) (k := m + 2) hk
    (by rw [Nat.add_sub_cancel]; exact_mod_cast hmain)
  calc x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    _ ≤ diagonalRamsey (m + 2) := by exact_mod_cast hlt

/-- **Spencer's lower bound (1975).** Every constant below `√2 / e` is eventually exceeded by
`R(k) / (k 2^(k/2))`. Problem 1029 asks for this for *every* real constant and stays open. -/
theorem eventually_lt_ratio_spencer {c : ℝ} (hc : c < √2 / exp 1) :
    ∀ᶠ k : ℕ in atTop, c < ratio k := by
  have hq : 0 < √2 / exp 1 := by positivity
  obtain ⟨a, ha, ha1⟩ : ∃ a, max 0 (c / (√2 / exp 1)) < a ∧ a < 1 :=
    exists_between (max_lt one_pos ((div_lt_one hq).2 hc))
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha
  have hca : c < a * (√2 / exp 1) := (div_lt_iff₀ hq).1 ((le_max_right _ _).trans_lt ha)
  have ht : Tendsto (fun k : ℕ => 2 * exp 1 ^ 2 * ((k : ℝ) ^ 2 * a ^ k)) atTop
      (nhds (2 * exp 1 ^ 2 * 0)) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_pos ha0])).const_mul _
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < a ^ 2 by positivity),
    eventually_ge_atTop 2] with k h1 h2
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine hca.trans ?_
  rw [ratio, lt_div_iff₀ (by positivity)]
  exact local_lt_diagonalRamsey h2 ha0 (by rw [← mul_assoc] at h1; exact h1.le)

end Ramsey
