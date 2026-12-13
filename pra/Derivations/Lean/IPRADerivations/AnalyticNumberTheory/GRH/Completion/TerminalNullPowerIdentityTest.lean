import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstHomogeneity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialMonomial

/-! A quantifier-free induction predicate for all multinomial coefficient identities of a fixed power. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientLaw (p F S H M d N i X a k j : PTm n) :=
  let A := degreeCounts (succ d) j N
  totalDegree A N ≐ k ⟶ coeff (pw p (succ H)) F (power p F S H (linear M d N i) k) j ≐
    scalarVector (pw p (succ H)) F (multinomial A N) (liftMonomial p F S H X a A N)
ipra_subst coefficientLaw [totalDegree,subst_degreeCounts,subst_coeff,subst_power,subst_linear,
  subst_scalarVector,subst_multinomial,subst_liftMonomial]

def coefficientError (p F S H P d N X a k j : PTm n) :=
  let A := degreeCounts (succ d) j N
  eqb (totalDegree A N) k * monus one (eqb (coeff (pw p (succ H)) F P j)
    (scalarVector (pw p (succ H)) F (multinomial A N) (liftMonomial p F S H X a A N)))
ipra_subst coefficientError [totalDegree,subst_degreeCounts,subst_coeff,subst_eqb,
  subst_scalarVector,subst_multinomial,subst_liftMonomial]

def lawData (p F S H P d N X a k : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT P (pairT d N)) (pairT (pairT X a) k))
ipra_subst lawData

def errorBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  coefficientError (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT v) (fstT (sndT v)) (sndT (sndT v)) (fstT (fstT w)) (sndT (fstT w)) (sndT w) (var 0)

def allCoefficients (p F S H M d N i X a k : PTm n) :=
  ap2 (sumF errorBody) (pw (succ d) N)
    (lawData p F S H (power p F S H (linear M d N i) k) d N X a k) ≐ zero
ipra_subst allCoefficients [subst_lawData,subst_power,subst_linear]

theorem error_body_at (p F S H P d N X a k j : PTm n) :
    Γ ⊢[PRAAx] inst2 errorBody j (lawData p F S H P d N X a k) ≐
      coefficientError p F S H P d N X a k j := by
  ipra_eval [errorBody,lawData,subst_coefficientError]

#print axioms error_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
