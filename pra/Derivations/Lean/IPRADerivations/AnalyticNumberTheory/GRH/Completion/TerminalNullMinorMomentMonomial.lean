import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentSelect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentBasis

/-! With no overflow, the full moment is the lifted output
coordinate of the single basis vector at the sum of the spaced degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorLift (fixedData subst_fixedData)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open Primes (prime)
open HeckeColengthResidueUnitSearch (coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_value (p F S H Q A l J c U b e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hU : Γ ⊢[PRAAx] le F (succ U))
    (h : Γ ⊢[PRAAx] within b e Q U)
    (fit : Γ ⊢[PRAAx] lt (bandIndex p J c (degreeCounts b e Q) Q) F) :
    Γ ⊢[PRAAx] moment (fixedData p F S H Q A l J c U) F Q (succ U) b e ≐
      visibleNat (entry (liftMul p F S H A
        (coordinateVector F (bandIndex p J c (degreeCounts b e Q) Q))) l) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hF := le_trans (Common.one_le_succ _) fit
  refine (basis_value _ _ _ _ _ _ _ _ _ _ _ _ pos hF hU h (fits_of_total _ _ _ _ _ _ fit)).eqTrans ?_
  exact visible_congr (entry_congr (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _)
    (selected_basis p F S H J c _ Q hp fit)) (.eqRefl _))

#print axioms monomial_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
