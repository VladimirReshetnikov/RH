import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffPartner

/-! Two enumerations of the original coupling. The flat one sends a
coordinate to its routed partner. The other sums one site row at a time. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceRowsData (p F S H X b m T k l : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT X (pairT b m)) (pairT T (pairT k l)))
ipra_subst sourceRowsData

def sourceRowsBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let b := fstT (sndT v)
  let s := quo (var 0) b
  sourceRow (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT v) b (sndT (sndT v)) s (entry (fstT w) s) (rem (var 0) b) (fstT (sndT w)) (sndT (sndT w))

theorem source_rows_at (p F S H X b m T k l i : PTm n) :
    Γ ⊢[PRAAx] inst2 sourceRowsBody i (sourceRowsData p F S H X b m T k l) ≐
      sourceRow p F S H X b m (quo i b) (entry T (quo i b)) (rem i b) k l := by
  ipra_eval [sourceRowsBody,sourceRowsData,subst_sourceRow,subst_entry]

def originGammaBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let p := fstT (fstT u)
  let F := sndT (fstT u)
  let S := fstT (sndT u)
  let H := sndT (sndT u)
  let j := routedIndex (fstT (sndT v) * sndT (sndT v)) (fstT w) (var 0)
  entry (liftMul p F S H (liftPower p F S H (entry (fstT v) (var 0)) (fstT (sndT w)))
    (entry (fstT v) j)) (sndT (sndT w))

def originGamma (p F S H X Q b m T k l : PTm n) :=
  ap2 (sumF originGammaBody) (Q*b*m) (sourceRowsData p F S H X b m T k l)
ipra_subst originGamma [subst_sourceRowsData]

theorem origin_gamma_at (p F S H X b m T k l i : PTm n) :
    Γ ⊢[PRAAx] inst2 originGammaBody i (sourceRowsData p F S H X b m T k l) ≐
      entry (liftMul p F S H (liftPower p F S H (entry X i) k)
        (entry X (routedIndex (b*m) T i))) l := by
  ipra_eval [originGammaBody,sourceRowsData,subst_entry,subst_liftMul,subst_liftPower,subst_routedIndex]

#print axioms source_rows_at
#print axioms origin_gamma_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
