import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTransferSix

/-! Specialize the balanced relation to a common finite Jacobi rectangle and choose simultaneous bounds for all six entries. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityChoices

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

theorem finite_name (B d T : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN rectangleF (finitePair B d T a b r s) := by
  let L := cutoff T
  exact NameTactics.pointCN_of_cross_left (TerminalVacuumJacobiSigmaParityRectangle.sum
    B d L L (count L) (count L) a b r s hB hd)

theorem finite_balance (B d T : PTm n) (a b r s t u v w : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let P := finitePair B d T
    Γ ⊢[PRAAx] balance rectangleF (P a b r s) (P t u v w) (P r s v w) (P t u a b) (P a b v w) (P t u r s) := by
  intro P
  let L := cutoff T
  have p (x y z i : ZT n) := finite_name B d T x y z i hB hd
  exact TerminalVacuumJacobiSigmaParityBalance.forward _ _ _ _ _ _ _
    (p a b r s) (p t u v w) (p r s v w)
    (p t u a b) (p a b v w) (p t u r s)
    (TerminalVacuumJacobiSigmaParityPlucker.identity B d L L (count L) (count L) a b r s t u v w hB hd)

def six (A B C D E F : PTm n) := (A+B)+(C+D)+(E+F)

theorem cover (A B C D E F K : PTm n) (h : Γ ⊢[PRAAx] le (six A B C D E F) K) :
    Γ ⊢[PRAAx] le A K ⋏ le B K ⋏ le C K ⋏ le D K ⋏ le E K ⋏ le F K := by
  have xy := le_trans (le_add_right _ _) h
  have x : Γ ⊢[PRAAx] le (A+B) K := le_trans (le_add_right _ _) xy
  have y : Γ ⊢[PRAAx] le (C+D) K := le_trans (le_add_left _ _) xy
  have z : Γ ⊢[PRAAx] le (E+F) K := le_trans (le_add_left _ _) h
  exact .andI (le_trans (le_add_right _ _) x) (.andI (le_trans (le_add_left _ _) x)
    (.andI (le_trans (le_add_right _ _) y) (.andI (le_trans (le_add_left _ _) y)
      (.andI (le_trans (le_add_right _ _) z) (le_trans (le_add_left _ _) z)))))

#print axioms finite_name
#print axioms finite_balance
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityChoices
