import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherence

/-! Use the rectangular minor product directly at each source site. The auxiliary direction factors are absent. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open MinorAxis (setup setup_at sField vField mField qField)
open MinorSite (count diagram radix)
open MinorSource (active)
open MinorSubst (minorProd subst_minorProd powerSites subst_powerSites)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Evaluate an active site at any right scalar before choosing a grid of samples. -/
theorem sample_product (T D Q b z s y : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let t := entry T s
    Γ ⊢[PRAAx] MinorSite.value (entry (active T D Q b z) s) (diagram D s) (radix D s) (count D s) y ≐
      minorProd (MinorSource.source t b z)
        (MinorSite.siteValues (MinorAxis.eField t) (radix D s) (mField t) (qField t) y)
        (mField t) (sField t) (vField t) (count D s) := by
  intro t
  have lay := setup_at T D Q s h hs
  have fit := MinorAxis.fits_of_prefix _ _ _ _ _ _ lay.andE₂ (MinorSite.valid_at D Q s ok hs)
  have a := (MinorAxis.actions_at (MinorSource.sample T Q b z) D Q s hs).eqTrans
    (MinorSource.action_sample T Q b z s (count D s) hs)
  unfold active
  ipra_rw [a,lay.andE₂] using [MinorSite.subst_value]
  exact MinorSite.value_eq_minor_product _ _ _ _ _ _ _ _ _ _ lay.andE₁ fit

theorem local_product (T D Z Q b z s : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let t := entry T s
    Γ ⊢[PRAAx] inst2 MinorSite.valueBody s (MinorSite.programData (active T D Q b z) D Z) ≐
      minorProd (MinorSource.source t b z) (MinorSource.rightTable T D Z s) (mField t)
        (sField t) (vField t) (count D s) :=
  (MinorSite.value_body_at _ _ _ _).eqTrans (sample_product T D Q b z s (entry Z s) h ok hs)

theorem coherent_piece (T D Z Q Y G C m N b z s : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (e : Γ ⊢[PRAAx] MinorSource.coherent T D Z Q Y G C m N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] inst2 MinorSite.valueBody s (MinorSite.programData (active T D Q b z) D Z) ≐
      minorProd (powerSites b z Q N m) Y m (sField (entry T s)) (vField (entry T s)) (count D s) := by
  have a := MinorSource.coherent_at _ _ _ _ _ _ _ _ _ _ e hs
  have c := a.andE₁
  unfold MinorSource.sharedAt at c
  ipra_rcases c as ⟨hm,hQ,hN,_,_,_⟩
  refine (local_product _ _ _ _ _ _ _ h ok hs).eqTrans ?_
  refine Prf.eqTrans ?_ (MinorSource.minor_change _ _ _ _ _ _ _ a.andE₂)
  unfold MinorSource.source
  ipra_rw [hm,hQ,hN] using [subst_minorProd,subst_powerSites]

#print axioms sample_product
#print axioms local_product
#print axioms coherent_piece

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
