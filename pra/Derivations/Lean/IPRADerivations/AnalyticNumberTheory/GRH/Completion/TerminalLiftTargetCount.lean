import IPRADerivations.Analysis.LinearAlgebra.Fillings.FillingCountDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectHeightReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMask
import IPRADerivations.Core.PredecessorBounds

/-! # Size of the final space of retained fillings

There are two slots per unit of weight. The square of the final
rank fits the far cutoff, leaving the second factor of that cutoff
and the weight base unused in the short-column allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis.FillingCountBound (diagram_dyadic)
open FinalLevelPlaceCount (fullCount full_count_eq)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDeterminantProduct (directRoom)
open TerminalGainCofinalSource (data geometry)
open TerminalLiftLevel (scale_bounds)
open TerminalLongFormBudget (rankFactor)
open TerminalRateAccount (units)
open TerminalRateDiagramRows (edgeRank)

variable {Γ : List (Fm PTm 1)}

def targetDimension (s : Inputs) (x t : PTm 1) := pred (edgeRank s x t (nearRank x))

theorem target_exponent (s : Inputs) (x t B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B zero
    let q := targetDimension s x t
    Γ ⊢[PRAAx] le (q*q*slots s x t) (two*z.far*units z) := by
  intro z q
  let r := edgeRank s x t (nearRank x)
  have place : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have wide := (scale_bounds s x t srcF large).andE₁
  ipra_rcases geometry s x t B zero srcF srcG place hB as ⟨_,hr,hm,hk,_⟩
  have sep := fixed_scale_separation s x t B srcF srcG place hB
  have sq : Γ ⊢[PRAAx] le (r*r) z.far :=
    le_trans (final_square (le_trans (by ipra_le!) wide) hr hm hk)
      (le_trans (pw_le_pw_exp sep.andE₁ (by ipra_le!)) sep.andE₂.andE₁)
  have slot : Γ ⊢[PRAAx] slots s x t ≐ two*units z := by
    have cnt : Γ ⊢[PRAAx] fullCount s.leftModulus x ≐ z.placeCount := full_count_eq _ _ srcF.andE₁ six
    change Γ ⊢[PRAAx] fullCount s.leftModulus x * (two*(x*z.base)) ≐ two*(z.placeCount*(x*z.base))
    exact (congrMul cnt (.eqRefl _)).eqTrans (by ipra_ring)
  have lower := Common.predecessor_le (Γ := Γ) r
  exact le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul
    (le_trans (Common.mul_le_mul lower lower) sq) (le_congr (.eqRefl _) slot (le_refl _)))

theorem target_width_bound (s : Inputs) (x t B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B zero
    Γ ⊢[PRAAx] le (targetWidth s x t) (pw two (two*z.far*units z)) := by
  intro z
  exact le_trans (diagram_dyadic lowerProgram _ _ _ _ _ (Common.le_pred_of_lt (last_room s x t)))
    (pw_le_pw_exp Common.one_le_two (target_exponent s x t B srcF srcG six large hB))

theorem target_exponent_room (s : Inputs) (t B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let q := targetDimension s cutoffCoordinate t
    Γ ⊢[PRAAx] le (q*q*slots s cutoffCoordinate t) (directRoom s t B) := by
  intro q
  let x := cutoffCoordinate
  let z := data s x t B zero
  have place : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have sep := fixed_scale_separation s x t B srcF srcG place hB
  have hN : Γ ⊢[PRAAx] le one z.far := le_trans (pw_one_le sep.andE₁ _) sep.andE₂.andE₁
  have base : Γ ⊢[PRAAx] le one z.base := le_trans (pw_one_le hN _) sep.andE₂.andE₂.andE₁
  have bound : Γ ⊢[PRAAx] le (two*z.far) (rankFactor z.far z.base) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (mul_le_mul_left two (mul_le_mul_left z.far hN)) base)
  exact le_trans (target_exponent s x t B srcF srcG six large hB) (mul_le_mul_right (units z) bound)

theorem target_width_room (s : Inputs) (t B : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (targetWidth s cutoffCoordinate t) (pw two (directRoom s t B)) := by
  exact le_trans (diagram_dyadic lowerProgram _ _ _ _ _ (Common.le_pred_of_lt (last_room s cutoffCoordinate t)))
    (pw_le_pw_exp Common.one_le_two (target_exponent_room s t B srcF srcG six large hB))

#print axioms target_exponent
#print axioms target_exponent_room

#print axioms target_width_bound
#print axioms target_width_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
