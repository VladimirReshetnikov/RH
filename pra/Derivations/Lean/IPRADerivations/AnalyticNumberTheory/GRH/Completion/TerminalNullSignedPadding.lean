import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedSummand

/-! Read one term of the Schur sum without referring to weights
or their reductions. The product has the common row denominator and
all out-of-range tuples contribute zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open RationalSupMetric (rowDenominator denominatorOf)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clearedWords (Q D X R : PTm n) := padded Q D X (clearRow R (pw D Q))

theorem twist_summand_valid (p F S H Q A D X R T l i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (pw D Q)) (fits : Γ ⊢[PRAAx] tupleFits Q D X i) :
    let a := numeratorOf (entry R i)
    let W := rowDenominator R (pw D Q)
    let c := quo W (denominatorOf (entry R i))
    Γ ⊢[PRAAx] ZT.eq (twistSummand p F S H Q A (clearedWords Q D X R) T l i)
      (a*ZT.ofNat c*ZT.ofNat (twistEntry p F S H Q A T l i)) := by
  intro a W c
  have term := twist_summand_at (Γ := Γ) p F S H Q A (clearedWords Q D X R) T l i
  have num : Γ ⊢[PRAAx] ZT.eq (numeratorOf (entry (clearedWords Q D X R) i)) (a*ZT.ofNat c) := by
    unfold clearedWords
    ipra_rw [padded_at Q D X _ i hi fits] using [subst_numeratorOf]
    exact clear_numerator R _ i hi
  apply ZT.derive
  rw [ZT.toZ_eq term,ZT.toZ_mul,ZT.toZ_eq num]
  simp only [ZT.toZ_mul]

theorem twist_summand_invalid (p F S H Q A D X R T l i s : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (pw D Q)) (hs : Γ ⊢[PRAAx] lt s Q)
    (bad : Γ ⊢[PRAAx] le (tupleFamily X s).size (digit D i s)) :
    Γ ⊢[PRAAx] ZT.eq (twistSummand p F S H Q A (clearedWords Q D X R) T l i) (ZT.ofNat zero) := by
  have term := twist_summand_at (Γ := Γ) p F S H Q A (clearedWords Q D X R) T l i
  have z := padded_invalid Q D X (clearRow R (pw D Q)) i s hi hs bad
  have first := (congrFst z).eqTrans (fst_pair _ _)
  have pos := (congrFst first).eqTrans (fst_pair _ _)
  have neg := (congrSnd first).eqTrans (snd_pair _ _)
  apply ZT.derive
  rw [ZT.toZ_eq term,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat]
  simp only [clearedWords,numeratorOf,ZT.toZ,natEq pos,natEq neg,LeanProofs.IPRA.Q.mk_zero,map_zero]
  ring

#print axioms twist_summand_valid
#print axioms twist_summand_invalid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
