import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedCoordinate

/-! Before the common determinant product, the weighted tuple sum is
the reduction of the signed dot product against the actual band products. -/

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

def exactTupleSum (p F S H Q R T N l : PTm n) :=
  exactCoordinate tupleBody R (tupleData p F S H Q zero T) l N

theorem exact_tuple_at (p F S H Q u R T N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let W := rowWeights p H u R N
    Γ ⊢[PRAAx] entry (tupleSum p F S H Q W T N) l ≐
      rem (signedWeight q (pw p u) (exactTupleSum p F S H Q R T N l)) q := by
  intro q W
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine signed_coordinate tupleWeight tupleBody tupleBody q (pw p u) N _ _ l R
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_
  dsimp only [q,W]
  ipra_enter [hi] using [subst_tupleData,subst_rowWeights,subst_signedWeight,subst_numeratorOf]
  ipra_scope i sh Δ shifting [p,F,S,H,Q,u,R,T,N,l]
  have a := row_weights_at p' H' u' R' N' i hi
  refine .andI ((tuple_weight _ _ _ _ _ _ _ _).eqTrans (congrAp2 remF a (.eqRefl _))) ?_
  have e := (tuple_body (Γ := Δ) p' F' S' H' Q' (rowWeights p' H' u' R' N') T' i).eqTrans
    (tuple_body p' F' S' H' Q' zero T' i).eqSymm
  exact congrAp2 remF (entry_congr e (.eqRefl _)) (.eqRefl _)

#print axioms exact_tuple_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
