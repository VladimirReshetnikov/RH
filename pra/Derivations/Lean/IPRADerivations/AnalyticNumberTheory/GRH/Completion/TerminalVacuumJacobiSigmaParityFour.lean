import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityDiagonal

/-! The unrestricted four-point identity for the fixed gauged Jacobi product, after passage from finite rectangles to the original Gaussian names. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityFour

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiNormalizedCofinal (inverseCap)
open TerminalVacuumJacobiSigmaParityRank (count)
open TerminalVacuumJacobiSigmaParityBudget (cutoff)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF)
open TerminalVacuumJacobiSigmaParityPaidTable (inner finitePair)
open TerminalVacuumJacobiSigmaParityFixed (fixedF fixed fixed_name square square_bound)
open TerminalVacuumJacobiSigmaParityBridge (depth precision errorCost comparison)
open TerminalVacuumJacobiSigmaParityBalance (prodF leftF balance relation left_name)
open TerminalVacuumJacobiSigmaParityScaled (rawCost scaled)
open TerminalVacuumJacobiSigmaParityTransferSix (total transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_balance (B d : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let P := fixed B d
    Γ ⊢[PRAAx] balance fixedF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s) := by
  intro P
  have p (x y z i : ZT n) := fixed_name B d x y z i hB hd
  exact GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ _
    (TerminalVacuumJacobiSigmaParityBalance.left_name _ _ _ _ _ (p a b r s) (p t u v w) (p r s v w) (p t u a b))
    (GaussianNameArithmetic.multiply_fast _ _ _ _ (p a b v w) (p t u r s))
    (TerminalVacuumJacobiSigmaParityDiagonal.diagonal B d a b r s t u v w hB hd)

theorem identity (B d : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let P := fixed B d
    Γ ⊢[PRAAx] relation fixedF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s) := by
  intro P
  have p (x y z i : ZT n) := fixed_name B d x y z i hB hd
  exact TerminalVacuumJacobiSigmaParityBalance.reverse _ _ _ _ _ _ _
    (p a b r s) (p t u v w) (p r s v w)
    (p t u a b) (p a b v w) (p t u r s) (exact_balance B d a b r s t u v w hB hd)

#print axioms exact_balance
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityFour
