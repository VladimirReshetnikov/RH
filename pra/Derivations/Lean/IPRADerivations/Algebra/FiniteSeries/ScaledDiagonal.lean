import IPRADerivations.Algebra.FiniteSeries.GapDiagonal

/-! # Scale only the initial square before applying the common coefficient -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gap_scaled_diagonal (p F R S N A t C a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    let T := succ t
    let G := gapRow p F R S N A p one T zero
    let add := jetAdd p F N
    let H := jetScale p F N a (jetPower p F R S N A two)
    Γ ⊢[PRAAx] jetAct p F R S N C (add H (add (add G G) (diagonalTail p F R S N A p t))) ≐
      gapSeries p F R S N A (fullGaps T) (diagonalWeights p F T C (coeffScale p F a C)) (succ T) T := by
  intro T G add H
  have pos := le_trans Common.one_le_two hp
  refine (jet_act_add _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine Prf.eqTrans ?_ (gap_diagonal_expansion _ _ _ _ _ _ _ _ _ hp hF hR).eqSymm
  exact jet_add_congr _ _ _
    ((jet_act_scale _ _ _ _ _ _ _ _ pos hF).eqTrans
      (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqSymm) (.eqRefl _)

#print axioms gap_scaled_diagonal

end LeanProofs.IPRA.Algebra.FiniteSeries
