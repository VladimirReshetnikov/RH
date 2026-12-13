import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleReplay

/-! Put a whole rational row over the computed product of its denominators.
Use unreduced rational codes so that the signed numerators entering the
tuple weights all carry exactly the same scalar. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open RationalSupMetric (numeratorOf denominatorOf rationalCode rationalCode_numerator
  rationalCode_denominator subst_numeratorOf subst_denominatorOf rowDenominator
  inner_quotient_clears rowDenominator_positive)
open RationalNormalForm (denominator_positive)
open RationalArithmetic (represents)
open RationalPrimeValuation (nonzero value value_of_representation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atDenominator (D q : PTm n) :=
  rationalCode (numeratorOf q * ZT.ofNat (quo D (denominatorOf q))) D
ipra_subst atDenominator [rationalCode]

private def clearBody : PTm 2 :=
  atDenominator (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def clearRow (R m : PTm n) :=
  sequence clearBody m (pairT (rowDenominator R m) R)

theorem clear_at (R m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (clearRow R m) i ≐ atDenominator (rowDenominator R m) (entry R i) := by
  refine (sequence_decode clearBody hi).eqTrans ?_
  ipra_eval [clearBody,subst_atDenominator,subst_entry]

theorem clear_denominator (R m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] denominatorOf (entry (clearRow R m) i) ≐ rowDenominator R m := by
  ipra_rw [clear_at R m i hi] using [subst_denominatorOf]
  exact rationalCode_denominator _ _ (Common.one_le_of_pos (rowDenominator_positive _ _))

theorem clear_numerator (R m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] ZT.eq (numeratorOf (entry (clearRow R m) i))
      (numeratorOf (entry R i)*ZT.ofNat (quo (rowDenominator R m) (denominatorOf (entry R i)))) := by
  ipra_rw [clear_at R m i hi] using [subst_numeratorOf]
  exact rationalCode_numerator _ _

theorem clear_represents (R m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] represents (entry (clearRow R m) i)
      (numeratorOf (entry R i)) (denominatorOf (entry R i)) := by
  apply ZT.derive
  have fact : Γ ⊢[PRAAx] rowDenominator R m ≐ denominatorOf (entry R i) *
      quo (rowDenominator R m) (denominatorOf (entry R i)) := inner_quotient_clears R m i hi
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (clear_numerator R m i hi),ZT.toZ_mul]
  simp only [ZT.toZ_ofNat,natEq (clear_denominator R m i hi),natEq fact,Q.mk_mul,map_mul]
  ring

#print axioms clear_at
#print axioms clear_denominator
#print axioms clear_numerator
#print axioms clear_represents

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
