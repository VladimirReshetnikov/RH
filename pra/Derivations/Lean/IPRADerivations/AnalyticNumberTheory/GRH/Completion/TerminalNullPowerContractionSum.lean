import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialNetwork

/-! Read the multinomial weight inside each term of the contraction.
The outer sum is a natural number until the final reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (scalarVector)

def contractionArgs (p F S H A X Y N j l : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT A N) (pairT (pairT X Y) (pairT j l)))
ipra_subst contractionArgs

def contractionBody : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT (fstT a)
  let F := sndT (fstT a)
  let S := fstT (sndT a)
  let H := sndT (sndT a)
  let b := sndT (var 1)
  let A := fstT (fstT b)
  let N := sndT (fstT b)
  let X := fstT (fstT (sndT b))
  let Y := sndT (fstT (sndT b))
  let j := fstT (sndT (sndT b))
  let l := sndT (sndT (sndT b))
  entry (liftWeighted p F H A N (monomialTerm p F S H A X Y N j (var 0))) l

def contractionSum (p F S H A X Y N j m l : PTm n) :=
  ap2 (sumF contractionBody) m (contractionArgs p F S H A X Y N j l)
ipra_subst contractionSum

theorem contraction_body_at (p F S H A X Y N j l k : PTm n) :
    Γ ⊢[PRAAx] inst2 contractionBody k (contractionArgs p F S H A X Y N j l) ≐
      entry (scalarVector (pw p (succ H)) F (multinomial A N) (monomialTerm p F S H A X Y N j k)) l := by
  change Γ ⊢[PRAAx] _ ≐ entry (liftWeighted p F H A N (monomialTerm p F S H A X Y N j k)) l
  ipra_eval [contractionBody,contractionArgs,subst_entry,subst_liftWeighted,subst_monomialTerm]

theorem contraction_sum_succ (p F S H A X Y N j k l : PTm n) :
    Γ ⊢[PRAAx] contractionSum p F S H A X Y N j (succ k) l ≐
      contractionSum p F S H A X Y N j k l +
        entry (scalarVector (pw p (succ H)) F (multinomial A N) (monomialTerm p F S H A X Y N j k)) l :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (contraction_body_at _ _ _ _ _ _ _ _ _ _ _))

#print axioms contraction_body_at
#print axioms contraction_sum_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
