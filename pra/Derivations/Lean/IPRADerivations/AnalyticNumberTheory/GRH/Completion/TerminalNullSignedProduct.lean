import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedTwist

/-! After distributing the common factor, take an exact sum of signed
numerators times the coordinates of the individual twisted products.
The scale and final remainder occur outside that sum. -/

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

def exactTwistSum (p F S H Q A R T N l : PTm n) :=
  exactCoordinate twistedTupleBody R (tupleData p F S H Q A T) l N

theorem exact_twist_at (p F S H Q u A R T N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let W := rowWeights p H u R N
    let Z := liftMul p F S H A (tupleSum p F S H Q W T N)
    Γ ⊢[PRAAx] entry Z l ≐ rem (signedWeight q (pw p u) (exactTwistSum p F S H Q A R T N l)) q := by
  intro q W Z
  refine (entry_congr (twist_distribute p F S H Q A W T N hp hF) (.eqRefl l)).eqTrans ?_
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine signed_coordinate _ _ twistedTupleBody q (pw p u) N _ _ l R
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_
  dsimp only [q,W]
  ipra_enter [hi] using [subst_tupleData,subst_rowWeights,subst_signedWeight,subst_numeratorOf]
  ipra_scope i sh Δ shifting [p,F,S,H,Q,u,A,R,T,N,l]
  have a := row_weights_at p' H' u' R' N' i hi
  refine .andI ((left_input _ _ _ _).eqTrans ((tuple_weight _ _ _ _ _ _ _ _).eqTrans
    (congrAp2 remF a (.eqRefl _)))) ?_
  exact congrAp2 remF (entry_congr (right_input _ _ _ _) (.eqRefl _)) (.eqRefl _)

#print axioms exact_twist_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
