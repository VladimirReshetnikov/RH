import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEndomorphismFactor

/-! # A choice of signed lift for the leading residue

The inverse J belongs to a chosen lift B. Computing the complementary
factor uses only the signed relation and this inverse pair. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedAction (q p D I R S U V P J B : PTm n) :=
  let e := unit (monicPacket q D R S)
  parameterPacket q p D I R S U V ⋏ le two I ⋏
    monicMul q D R S e P ≐ P ⋏ monicMul q D R S e J ≐ J ⋏
    monicMul q D R S J B ≐ e ⋏
    sumVector q D (monicMul q D R S P J) (generatorPower q D R S I) ≐ digitRows q D zero

theorem signed_action_factor (q p D I R S U V P J B : PTm n)
    (signed : Γ ⊢[PRAAx] signedAction q p D I R S U V P J B) :
    Γ ⊢[PRAAx] isogenyFactor q p D I R S P (endomorphismComplement q D I R S V J) := by
  unfold signedAction at signed
  ipra_rcases signed as ⟨packet,_,fixed,_,inv,root⟩
  have size : Γ ⊢[PRAAx] I ≐ monus (succ I) one :=
    ((congrMonus (succ_eq_add_one I) (.eqRefl one)).eqTrans (add_monus I one)).eqSymm
  ipra_rw [size] at root using [subst_sumVector,subst_generatorPower]
  exact endomorphism_factor _ _ _ _ _ _ _ _ _ _ _ _ packet size fixed inv root

#print axioms signed_action_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
