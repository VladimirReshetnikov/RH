import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTurnRead

/-! Read the four chart equations on the packed atlas. The
orientation program indexes the lower class by dividing the final
label by the local degree. The marked split itself used the raw
slot, so it does not depend on that label. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (Atlas orientation label)
open SpreadNeighborIsometries (Matrices chart vector base)
open SpreadNeighborSource (original)
open SpreadNeighborTurn (equations subst_equations)
open SpreadNeighborLattice (preserves subst_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : Program} {F G : PTm 2} {E : PTm 1} {d y z N L t u : PTm n}

theorem chart_read (A : Program) (U : Matrices) (K : Atlas) (F G : PTm 2) (E : PTm 1)
    (e : Γ ⊢[PRAAx] original A.connect.install.source (label K d y) y ≐ A.destination d y)
    (v : Γ ⊢[PRAAx] inst1 previous y ≐ z)
    (a : Γ ⊢[PRAAx] equations (A.forward (input F d y) d z y) (A.backward (input G d y) d z y)
      (vector U d y) (inst1 E y) (A.reference (input G d y) d z y) (A.rotation d z y) N) :
    Γ ⊢[PRAAx] chart (A.orientedMaps U F G E) K N d y := by
  let j := label K d y
  have r := rotation_at A d y j e
  have b := basis_at (Γ := Γ) A G d y
  ipra_rw [← v] at a using [subst_equations,subst_forward,subst_backward,subst_reference,subst_rotation]
  ipra_rw [← b,← r] at a using [subst_equations]
  rw [← map_at,← inverse_at,← target_read E j y] at a
  exact .andI a.andE₁.andE₁ (.andI a.andE₁.andE₂ a.andE₂)

theorem trace_read (A : Program) (U : Matrices) (F G : PTm 2) (E : PTm 1)
    (v : Γ ⊢[PRAAx] inst1 previous y ≐ z)
    (a : Γ ⊢[PRAAx] preserves A.forms L N t u (A.forward (input F d y) d z y)) :
    Γ ⊢[PRAAx] preserves A.forms L N t u (inst2 (A.orientedMaps U F G E).map d y) := by
  change Γ ⊢[PRAAx] preserves A.forms L N t u (inst2 (A.mapProgram F) d y)
  rw [map_at]
  ipra_rw [v] using [subst_preserves,subst_forward]
  exact a

#print axioms chart_read
#print axioms trace_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
