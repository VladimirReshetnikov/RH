import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteUniformLabels

/-! Place pointwise coefficient recovery under the site and coefficient
binders of the actual replay. Both bound variables remain independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorAxis (setup subst_setup)
open MinorSource (records subst_records subst_active)
open SourceEvaluation (replayAgreement localRows rowsAgree rowAgrees siteVectors subst_rawSites)
open ReplayLinear (inputs subst_input subst_unitTable)

variable {Γ : List (Fm PTm 1)}

theorem uniform_of_pointwise (point : Pointwise) (a : FamilyNetwork 1) (P E V G C b d z : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (h : Γ ⊢[PRAAx] labels a.records a.m a.Q) :
    let T := records a.records E V G C a.m a.Q b
    Γ ⊢[PRAAx] replayAgreement a P b T (inputs a (succ P) b (unitInput a b) d z) d z := by
  dsimp only [replayAgreement,localRows,rowsAgree,rowAgrees]
  ipra_enter [hs,hj] with [hp,hb,shape,ok,h] using [Fermat.subst_prime,subst_setup,subst_records,
    MinorSite.subst_valid,subst_labels,siteVectors,subst_rawSites,inputs,subst_input,
    unitInput,subst_unitTable,MinorSubst.subst_volume,FamilyNetwork.degree,FamilyNetwork.directions,
    FamilyNetwork.spacing,subst_tupleWidth,subst_radixNetwork,subst_tupleRadices,
    SourceEvaluation.matrix,subst_active,subst_visibleNat,MinorLift.horizon,MinorLift.subst_bound,
    FamilyNetwork.fullBase,subst_retainedBase]
  let lift (t : PTm 1) : PTm 3 := Syn.shift (Syn.shift t)
  let a' : FamilyNetwork 3 :=
    ⟨lift a.records,lift a.p,lift a.J,lift a.S,lift a.m,lift a.N,lift a.r,lift a.Q,
      lift a.marks,lift a.counts,lift a.forward,lift a.inverse,lift a.edges⟩
  have lab := labels_at _ _ _ _ h hs
  exact point a' (lift P) (lift E) (lift V) (lift G) (lift C) (lift b) (var 1) (lift d)
    (lift z) (var 0) hp hs hb shape ok lab.andE₁ lab.andE₂.andE₁ lab.andE₂.andE₂ hj

#print axioms uniform_of_pointwise

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
