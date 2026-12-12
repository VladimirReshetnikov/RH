import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitCeiling

/-! At the short volume halves the two gain coordinates cancel
exactly. The coefficient of the main height is the selected rank
minus the target dimension. Hence taking all three coordinates zero
gives the largest allowable price once the rank bound is known. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PolynomialBisection (zle_scale zle_trans)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGreedyScalar (rank translates)
open SpreadRamifiedOrbit (count)
open TerminalAmountReserve (error level)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalJoinNearBound (base farCutoff charge loss left right)
open TerminalJoinRows (shortPos shortNeg)
open TerminalOrbitComparison (Columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def amount (N B l r v H U X Y gp gm e i : PTm n) :=
  completionHeightDifference N B l r v H U (shortPos r H U Y gp e) (shortNeg r X gm) gp gm i

private theorem cancel (N B l r v H U X Y gp gm e i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (amount N B l r v H U X Y gp gm e i)
      (amount N B l r v H U X Y zero zero e i) := by
  apply ZT.derive
  simp only [amount,completionHeightDifference,shortPos,shortNeg,ZT.toZ]
  ipra_simps
  ring

private theorem maximal (N B l r v H U X Y gp gm e i : PTm n) (h : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] zle (amount N B l r v H U X Y gp gm e i)
      (amount N B l r v zero U X Y zero zero e i) := by
  have m := mul_le_mul_right H h
  apply zle_of_comb (sl m) ?_ (nn_sl m)
  simp only [sl_def,amount,completionHeightDifference,shortPos,shortNeg,ZT.toZ]
  ipra_simps
  ring

variable {Δ : List (Fm PTm 1)} (S : Inputs) (t M : PTm 1) (a : Columns)

def selected :=
  rank S cutoffCoordinate t M a.preimage a.spanRank a.target
    (count a.blocks a.interior a.factors) a.datum

private def indexCharge :=
  let s := count a.blocks a.interior a.factors
  charge S cutoffCoordinate t M (translates S cutoffCoordinate t M a.target s) s

theorem gains_cancel (H gp gm : PTm 1) :
    Δ ⊢[PRAAx] ZT.eq (target S t M a H gp gm) (target S t M a H zero zero) :=
  cancel (farCutoff S cutoffCoordinate t) (base S cutoffCoordinate t) (level S cutoffCoordinate t M)
    (selected S t M a) a.target H (loss S cutoffCoordinate t M) (left S cutoffCoordinate t M)
    (right S cutoffCoordinate t M) gp gm (error S cutoffCoordinate t M (selected S t M a))
    (indexCharge S t M a)

theorem maximal_at_zero (H gp gm : PTm 1) (h : Δ ⊢[PRAAx] le (selected S t M a) a.target) :
    Δ ⊢[PRAAx] zle (target S t M a H gp gm) (target S t M a zero zero zero) :=
  maximal (farCutoff S cutoffCoordinate t) (base S cutoffCoordinate t) (level S cutoffCoordinate t M)
    (selected S t M a) a.target H (loss S cutoffCoordinate t M) (left S cutoffCoordinate t M)
    (right S cutoffCoordinate t M) gp gm (error S cutoffCoordinate t M (selected S t M a))
    (indexCharge S t M a) h

theorem price_at_zero (z : Data) (H gp gm : PTm 1)
    (h : Δ ⊢[PRAAx] le (selected S t M a) a.target)
    (price : Δ ⊢[PRAAx] z.price (target S t M a H gp gm)) :
    Δ ⊢[PRAAx] z.price (target S t M a zero zero zero) := by
  have inc := zle_scale (z.power*Products.fact (z.mesh*z.cutoff)) (maximal_at_zero S t M a H gp gm h)
  refine zle_trans price ?_
  ipra_zle zsl inc

#print axioms gains_cancel
#print axioms maximal_at_zero
#print axioms price_at_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling
