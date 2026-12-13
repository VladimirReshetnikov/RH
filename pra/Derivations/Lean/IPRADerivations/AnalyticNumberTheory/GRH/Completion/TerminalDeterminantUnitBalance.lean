import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnitFee

/-! The explicit unit row discharges the first net-price condition at the repeated rank for any residual row and any prime weights. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_zero)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalGainCopies (copies repeated)
open TerminalGainFold (weighted)

variable {Γ : List (Fm PTm 1)}

theorem unit_balance (z : SourceData) (A r K Z h : PTm 1) (R : ZB) (w : PTm 2) (N : PTm 1)
    (hQ : Γ ⊢[PRAAx] le one z.conductor)
    (hx : Γ ⊢[PRAAx] le one z.near)
    (hN : Γ ⊢[PRAAx] le z.near z.far)
    (hb : Γ ⊢[PRAAx] le one z.base)
    (div : Γ ⊢[PRAAx] dvd (z.conductor*z.far) z.base)
    (inside : Γ ⊢[PRAAx] le z.far N) :
    let F := fact z.far
    let J := K*Z
    let r' := K*(Z*(clearing z A*h*r))
    let U := allUnits z w z.far (var 0)
    let W := (weighted (copies (correction z A r R) (J*h)) w).sum N (var 0)
    let W' := ZT.ofNat (J*h)*(weighted R w).sum N (var 0)
    Γ ⊢[PRAAx] zle (ZT.ofNat F*W)
      (ZT.ofNat (r'*z.lifts*z.rank*U)+ZT.ofNat F*W') := by
  intro F J r' U W W'
  have rep := repeated (Γ := Γ) (correction z A r R) w (J*h) N (var 0)
  rw [at_variable] at rep
  have total := correction_sum z A r R w N hQ hx hN hb div inside
  refine PolynomialBisection.zle_congr ?_ rfl (PolynomialBisection.zle_refl _)
  unfold W W' r' clearing F
  simp only [ZT.toZ_mul,ZT.toZ_eq rep,ZT.toZ_eq total,ZT.toZ_add,ZT.toZ_ofNat,J,U,Q.mk_mul,map_mul]
  ring

#print axioms unit_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
