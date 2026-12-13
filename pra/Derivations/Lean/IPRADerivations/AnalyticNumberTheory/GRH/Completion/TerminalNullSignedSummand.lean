import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedProduct

/-! Each term of the exact twisted sum is the integer numerator of
a single row entry times the chosen coordinate of its determinant product. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_body_at (f : PTm 2) (R x l i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((signedBody f).val i (pairT R (pairT x l)))
      (numeratorOf (entry R i)*ZT.ofNat (entry (inst2 f i x) l)) := by
  have h := signed_parts_at (Γ := Γ) f R x l i
  apply ZT.derive
  rw [← ZT.toZ_eq (signed_entry_value (Γ := Γ) f R x l i)]
  exact congrArg₂ (· - ·) (natEq h.andE₁) (natEq h.andE₂)

def twistSummand (p F S H Q A R T l i : PTm n) :=
  (signedBody twistedTupleBody).val i (pairT R (pairT (tupleData p F S H Q A T) l))

def twistEntry (p F S H Q A T l i : PTm n) :=
  entry (liftMul p F S H A (bandProduct p F S H (entry T i) Q)) l

theorem twist_summand_at (p F S H Q A R T l i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (twistSummand p F S H Q A R T l i)
      (numeratorOf (entry R i)*ZT.ofNat (twistEntry p F S H Q A T l i)) := by
  have h := signed_body_at (Γ := Γ) twistedTupleBody R (tupleData p F S H Q A T) l i
  ipra_rw [twisted_tuple_body] at h using [subst_entry]
  exact h

theorem exact_twist_step (p F S H Q A R T N l : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (exactTwistSum p F S H Q A R T (succ N) l)
      (exactTwistSum p F S H Q A R T N l + twistSummand p F S H Q A R T l N) := by
  apply ZT.derive
  unfold exactTwistSum exactCoordinate twistSummand
  rw [ZB.toZ_sum_succ,ZT.toZ_add]

#print axioms signed_body_at
#print axioms twist_summand_at
#print axioms exact_twist_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
