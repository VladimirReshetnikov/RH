import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationRaw

/-! Each interpolation point now reads a single unscaled product of ordinary determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open MinorAxis (setup subst_setup setup_at sField vField subst_sField subst_vField
  mField qField nField subst_mField subst_qField subst_nField)
open MinorSite (count subst_count diagram radix)
open MinorSource (sites targets width subst_sites subst_targets subst_width active subst_active)
open MinorSubst (minorProd subst_minorProd minor_product_at minorProductBody
  actionData subst_actionData subst_minorAt powerSites subst_powerSites)
open GaussianRationalFiniteProduct (product_split product_congr_bounded offset_at qprod subst_qprod
  product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (columnSumBody)
open MinorLift (points subst_points)
open MinorSource (table subst_table records subst_records addressed subst_addressed)
open MinorLift (subst_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawTerm (T D Q b z m N d F M u : PTm n) :=
  qmul (MinorLift.weight d F Q u)
    (minorProd (powerSites b z Q N m) (MinorSource.table T D (points M Q u) Q) m
      (sites T D Q) (targets T D Q) (width D Q))
ipra_subst rawTerm [MinorLift.subst_weight,MinorSource.subst_table]

theorem raw_summand (T D Q G C b z m N d F M u : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (addr : Γ ⊢[PRAAx] addressed T D Q G C m N) :
    Γ ⊢[PRAAx] inst2 (columnSumBody grid) u
      (pairT (MinorSource.words D Q) (parameters (active T D Q b z) D Q d F M)) ≐
      rawTerm T D Q b z m N d F M u :=
  (summand _ _ _ _ _ _ _ ok).eqTrans
    (qmul_congr (.eqRefl _) (raw_product T D (points M Q u) Q G C m N b z h ok addr))

theorem record_summand (D E V Q G C b z m N d F M u : PTm n)
    (h : Γ ⊢[PRAAx] setup (records D E V G C m Q N) D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    let T := records D E V G C m Q N
    Γ ⊢[PRAAx] inst2 (columnSumBody grid) u
      (pairT (MinorSource.words D Q) (parameters (active T D Q b z) D Q d F M)) ≐
      rawTerm T D Q b z m N d F M u :=
  raw_summand _ _ _ G C _ _ _ _ _ _ _ _ h ok (MinorSource.records_addressed _ _ _ _ _ _ _ _)

#print axioms raw_summand
#print axioms record_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
