import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetWhole

/-! Use the panel itself as the link in the open-place estimate. The multiplier is the retained dimension and the sole remaining price is a finite sum of squared integer entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGramEntries (Coordinates)
open SpreadLinkEnergy (panel coefficient energy)
open SpreadFixerScore (multiplier)
open SpreadFixerAbsorption (remainder)
open SpreadMinorBudget (admissible)
open SpreadLinkFixer (open_places residual)
open SpreadLinkReduction (Tables)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tables (C : Coordinates) : Tables :=
  ⟨panel C, one, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero, zero⟩

def amount (C : Coordinates) (G y : PTm n) :=
  ap2 (sumF (coefficient (panel C))) G y
ipra_subst amount

def fits (C : Coordinates) (G y b v A : PTm n) :=
  le (pw b (num 4)*(v*amount C G y)) ((pw b (num 4)+one)*A)
ipra_subst fits

theorem dimensions (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 3) b) :
    Γ ⊢[PRAAx] admissible b (pw b (num 10)) zero zero zero :=
  .andI hb (.andI (zero_le _) (.andI (by ipra_le!) (.andI (zero_le _)
    (.andI (le_refl _) (pw_le_pw_exp (by ipra_le! with [hb]) (by ipra_le!))))))

theorem unit_weight (b z i v : PTm n) :
    Γ ⊢[PRAAx] multiplier zero b zero z i v ≐ v := by
  unfold multiplier
  simp only [inst2,PTm.subst_zero]
  exact (congrMul (.eqRefl _) (pw_zero _)).eqTrans (by ipra_ring)

theorem exact_open (C : Coordinates) (G y b z i u v A : PTm n)
    (e : Γ ⊢[PRAAx] fits C G y b v A) :
    Γ ⊢[PRAAx] open_places C (panel C) one zero G y (pairT i z) u
      (multiplier zero b zero z i v) b A := by
  refine .andI ?_ ?_
  · exact le_congr (congrMul (.eqRefl _) (congrMul (unit_weight _ _ _ _)
      (whole _ _ _ _ _))).eqSymm (.eqRefl _) e
  · unfold SpreadLinkFixer.residual
    ipra_rw [zero_energy]
    exact le_congr (by ipra_ring) (.eqRefl _) (zero_le _)

#print axioms dimensions
#print axioms unit_weight
#print axioms exact_open

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
