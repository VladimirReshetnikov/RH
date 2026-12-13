import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistProduct

/-! Use the height multiplicity at the local source rank exactly when the target rank is larger, as in the Schur determinant factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_one_iff lt_of_lt_bit_ne_zero subst_ltBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceRank (X s : PTm n) := (tupleFamily X s).rank
ipra_subst sourceRank [tupleFamily,subst_entry]

def schurExponent (X K b s : PTm n) :=
  let h := sourceRank X s
  ltBit h b * entry (entry K s) h
ipra_subst schurExponent

def schurExponentBody : PTm 2 :=
  schurExponent (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def schurExponents (X K b Q : PTm n) := sequence schurExponentBody Q (pairT X (pairT K b))
ipra_subst schurExponents

theorem schur_exponent_at (X K b Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (schurExponents X K b Q) s ≐ schurExponent X K b s := by
  refine (sequence_decode _ hs).eqTrans ?_
  ipra_eval [schurExponentBody,subst_schurExponent]

theorem schur_exponent_active (X K b Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hb : Γ ⊢[PRAAx] lt (sourceRank X s) b) :
    Γ ⊢[PRAAx] entry (schurExponents X K b Q) s ≐ entry (entry K s) (sourceRank X s) :=
  (schur_exponent_at _ _ _ _ _ hs).eqTrans
    ((congrMul ((lt_bit_one_iff _ _).iffMpr hb) (.eqRefl _)).eqTrans (one_mul _))

theorem schur_exponent_inactive (X K b Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hb : Γ ⊢[PRAAx] le b (sourceRank X s)) :
    Γ ⊢[PRAAx] entry (schurExponents X K b Q) s ≐ zero := by
  refine (schur_exponent_at _ _ _ _ _ hs).eqTrans (mul_eq_zero_of_left ?_)
  ipra_cases (eq_or_ne (ltBit (sourceRank X s) b) zero) as [z,nz] with [hb]
  · exact z
  exact lt_irrefl _ _ (le_trans (lt_of_lt_bit_ne_zero nz) hb)

#print axioms schur_exponent_at
#print axioms schur_exponent_active
#print axioms schur_exponent_inactive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
