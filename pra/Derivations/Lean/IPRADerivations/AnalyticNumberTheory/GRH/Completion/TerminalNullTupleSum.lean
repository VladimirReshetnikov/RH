import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandModel

/-! Form a weighted sum of products indexed by a word of local row numbers. Reduce the signed weights first so that discarded rows contribute literal zero. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleData (p F S H Q A T : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT Q (pairT A T))
ipra_subst tupleData

def tupleWeight : PTm 2 :=
  let x := fstT (var 1)
  let q := pw (fstT (fstT x)) (succ (sndT (sndT x)))
  rem (entry (fstT (sndT (sndT (var 1)))) (var 0)) q

def tupleBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  bandProduct (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (entry (sndT (sndT y)) (var 0)) (fstT y)

def tupleSum (p F S H Q A T L : PTm n) :=
  weightedVector tupleWeight tupleBody (pw p (succ H)) F L (tupleData p F S H Q A T)
ipra_subst tupleSum

theorem tuple_weight (p F S H Q A T w : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleWeight w (tupleData p F S H Q A T) ≐ rem (entry A w) (pw p (succ H)) := by
  ipra_eval [tupleWeight,tupleData,subst_entry]

theorem tuple_body (p F S H Q A T w : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleBody w (tupleData p F S H Q A T) ≐ bandProduct p F S H (entry T w) Q := by
  ipra_eval [tupleBody,tupleData,subst_bandProduct,subst_entry]

theorem tuple_summand (p F S H Q A T l w : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody tupleWeight tupleBody) w (pairT (tupleData p F S H Q A T) l) ≐
      rem (entry A w) (pw p (succ H)) * entry (bandProduct p F S H (entry T w) Q) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans
    (congrMul (tuple_weight _ _ _ _ _ _ _ _) (entry_congr (tuple_body _ _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms tuple_weight
#print axioms tuple_body
#print axioms tuple_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
