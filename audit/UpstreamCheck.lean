/-
The three definitions inside `namespace Upstream` are extracted verbatim from Formal Conjectures,
commit 384a0d0e79b08027ae992a3feda8fa75c794806a,
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean.
Copyright 2025 The Formal Conjectures Authors, Apache License 2.0.
-/
import Ramsey

namespace Upstream
open SimpleGraph hiding graphRamsey classicalRamsey diagonalRamsey

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  classicalRamsey k k

end Upstream

theorem upstream_classicalRamsey_eq :
    @Upstream.classicalRamsey = @SimpleGraph.classicalRamsey := rfl

theorem upstream_diagonalRamsey_eq :
    @Upstream.diagonalRamsey = @SimpleGraph.diagonalRamsey := rfl

open Filter in
/-- The full Problem 1029 statement over the extracted definitions, as an equivalence only. -/
theorem upstream_erdos_1029_iff :
    Tendsto (fun k : ℕ ↦ (Upstream.diagonalRamsey k : ℝ) /
      ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))) atTop atTop
      ↔ ∀ c : ℝ, ∀ᶠ k : ℕ in atTop, c < Ramsey.ratio k := Ramsey.erdos_1029_iff

#print axioms upstream_classicalRamsey_eq
#print axioms upstream_diagonalRamsey_eq
#print axioms upstream_erdos_1029_iff
