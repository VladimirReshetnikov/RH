import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationNode

/-! Write the Gaussian contraction as a single weighted sum of raw products. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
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

variable {Δ : List (Fm PTm 1)}

def rawBody (T D Q b z m N d F M : PTm 1) : PTm 2 :=
  let x := var 1
  rawTerm (inst1 T x) (inst1 D x) (inst1 Q x) (inst1 b x) (inst1 z x) (inst1 m x)
    (inst1 N x) (inst1 d x) (inst1 F x) (inst1 M x) (var 0)

theorem raw_body_at (T D Q b z m N d F M : PTm 1) (u x : PTm n) :
    inst2 (rawBody T D Q b z m N d F M) u x =
      rawTerm (inst1 T x) (inst1 D x) (inst1 Q x) (inst1 b x) (inst1 z x) (inst1 m x)
        (inst1 N x) (inst1 d x) (inst1 F x) (inst1 M x) u := by
  simp only [rawBody,inst2,subst_rawTerm,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]

def rawSum (T D Q b z m N d F M : PTm 1) :=
  GaussianRationalFiniteSum.sum (rawBody T D Q b z m N d F M) (pw M Q) (var 0 : PTm 1)

theorem raw_sum (T D Q G C b z m N d F M : PTm 1)
    (h : Δ ⊢[PRAAx] setup T D Q) (ok : Δ ⊢[PRAAx] MinorSite.valid D Q)
    (addr : Δ ⊢[PRAAx] addressed T D Q G C m N) :
    Δ ⊢[PRAAx] contraction (active T D Q b z) D Q d F M ≐ rawSum T D Q b z m N d F M := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody grid) (rawBody T D Q b z m N d F M)
    (pw M Q) (pairT (MinorSource.words D Q) (parameters (active T D Q b z) D Q d F M)) (var 0) ?_
  ipra_enter [_hu] with [h,ok,addr] using [subst_setup,MinorSite.subst_valid,subst_addressed,
    MinorSource.subst_words,subst_parameters,subst_active,subst_pairT]
  rw [← GaussianRationalFubini.column_sum_body_at,raw_body_at]
  simp only [MinorLift.substitute_slot]
  exact raw_summand _ _ _ _ _ _ _ _ _ _ _ _ _ h ok addr

#print axioms raw_body_at
#print axioms raw_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
