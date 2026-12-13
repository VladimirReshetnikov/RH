import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedCoordinate

/-! Expand the common determinant multiplication over the tuple sum.
The argument slots for weights and for vector values remain separate. -/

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

def twistedTupleBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let p := fstT (fstT x)
  let F := sndT (fstT x)
  let S := fstT (sndT x)
  let H := sndT (sndT x)
  liftMul p F S H (fstT (sndT y))
    (bandProduct p F S H (entry (sndT (sndT y)) (var 0)) (fstT y))

theorem twisted_tuple_body (p F S H Q A T w : PTm n) :
    Γ ⊢[PRAAx] inst2 twistedTupleBody w (tupleData p F S H Q A T) ≐
      liftMul p F S H A (bandProduct p F S H (entry T w) Q) := by
  ipra_eval [twistedTupleBody,tupleData,subst_liftMul,subst_bandProduct,subst_entry]

theorem left_input (f : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (fstB f) i (pairT x y) ≐ inst2 f i x := by
  rw [inst2_fstB]
  ipra_rw [fst_pair] using [subst_inst2]

theorem right_input (f : PTm 2) (x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (sndB f) i (pairT x y) ≐ inst2 f i y := by
  rw [inst2_sndB]
  ipra_rw [snd_pair] using [subst_inst2]

theorem twist_distribute (p F S H Q A W T N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H A (tupleSum p F S H Q W T N) ≐
      weightedVector (fstB tupleWeight) (sndB twistedTupleBody) (pw p (succ H)) F N
        (pairT (tupleData p F S H Q W T) (tupleData p F S H Q A T)) := by
  unfold tupleSum
  refine lift_weighted _ _ _ _ p F S H _ _ _ _ hp hF ?_
  ipra_enter [_hi] using [subst_tupleData]
  ipra_scope i sh Δ shifting [p,F,S,H,Q,A,W,T]
  refine .andI (left_input _ _ _ _).eqSymm ?_
  refine .eqTrans ?_ (right_input _ _ _ _).eqSymm
  ipra_rw [tuple_body p' F' S' H' Q' W' T' i,twisted_tuple_body p' F' S' H' Q' A' T' i]
    using [subst_liftMul]

#print axioms twisted_tuple_body
#print axioms left_input
#print axioms right_input
#print axioms twist_distribute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
