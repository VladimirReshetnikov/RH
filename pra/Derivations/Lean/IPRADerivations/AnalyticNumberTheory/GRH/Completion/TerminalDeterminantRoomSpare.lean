import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower

/-! The unused allowance at the original dimensions has two exact
contributions. One comes from the rank inequality, the other from the
remainder of the division selecting the number of translates. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open TerminalLongFormBudget (rankFactor completionCost)
open TerminalJoinNearBound (baseLogNum baseLogDen base farCutoff rankFraction loss charge placeCount)
open TerminalAmountReserve (level)
open TerminalJoinComparison (lossWeight lossScale)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open EffectiveIndexPayment (indexCharge errorUnit)
open SpreadSelectionCount (stepCount)
open SpreadGreedyScalar (translates)

variable {Γ : List (Fm PTm 1)}

def indexRest (v d A L Z C : PTm 1) := rem (num 3*v*L) (d*Z)*(A*pw L (num 3))*C

def rankRest (K r v : PTm 1) := monus ((K+one)*r) (K*v)

theorem index_division (v d A L Z C : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) (hz : Γ ⊢[PRAAx] le one Z) :
    Γ ⊢[PRAAx] indexCharge (stepCount v d L Z) d A L Z C+indexRest v d A L Z C ≐
      num 3*v*((A*pw L (num 4))*C) := by
  have hi := (div_mod_at (x := num 3*v*L) (Common.pos_of_one_le (Common.one_le_mul _ _ hd hz))).andE₁
  have h : Γ ⊢[PRAAx] pw L (num 4) ≐ pw L (num 3)*L := pw_succ L (num 3)
  unfold indexCharge errorUnit stepCount indexRest
  ipra_rw [h]
  ipra_lc -𝔞 (A*pw L (num 3)*C)*natEq hi

theorem completion_rest (N b ℓ r v : PTm 1)
    (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] le (rankFactor N b*v) ((rankFactor N b+one)*r)) :
    Γ ⊢[PRAAx] completionCost N b ℓ r v+rankRest (rankFactor N b) r v*ℓ ≐ v*ℓ := by
  unfold completionCost rankRest
  ipra_lc -𝔞 ((rankFactor N b+one)*ℓ)*natEq (eq_add_of_le rv) - 𝔞 ℓ*natEq (eq_add_of_le fit)

variable (s : Inputs) (n t B r v d : PTm 1)

def remainder :=
  let q := atNear s n t
  indexRest v d (lossWeight q (totalPlaceCount n) n) (baseLogNum s n t B) (baseLogDen s n t B)
    (lossScale q (placeCount s n t) (totalPlaceCount n) n)

def spare :=
  rankRest (rankFactor (farCutoff s n t) (base s n t)) r v*level s n t B+two*remainder s n t B v d

theorem index_remainder (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] charge s n t B (translates s n t B v d) d+remainder s n t B v d ≐
      num 3*v*loss s n t B :=
  index_division v d _ (baseLogNum s n t B) (baseLogDen s n t B) _ hd (factorial_positive _)

theorem original_room (hd : Γ ⊢[PRAAx] le one d) (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] rankFraction s n t r v) :
    let ℓ := level s n t B
    let U := loss s n t B
    let idx := charge s n t B (translates s n t B v d) d
    Γ ⊢[PRAAx] room (farCutoff s n t) (base s n t) ℓ U idx v r + spare s n t B r v d ≐
      perCopy r v ℓ U := by
  intro ℓ U idx
  have i : Γ ⊢[PRAAx] idx+remainder s n t B v d ≐ num 3*v*U := index_remainder s n t B v d hd
  have a := completion_rest (farCutoff s n t) (base s n t) ℓ r v rv fit
  unfold room spare perCopy
  ipra_lc natEq a + 2*natEq i

#print axioms index_division
#print axioms completion_rest
#print axioms index_remainder
#print axioms original_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
