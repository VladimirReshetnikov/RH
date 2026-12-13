import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisDigits

/-! At the digit selected by a nonzero direction product, both actual
Cauchy–Binet minor products are nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalTupleExpansion (choice_body_at)
open GaussianRationalProductAlgebra (product_zero_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorSite (localLeft localRight subst_localLeft subst_localRight)
open MinorSite (prefixDiagram prefixActions siteValues prefix_count prefix_right prefix_left)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open MinorSubst (leftValue rightValue wordCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def survives (t b z r i : PTm n) :=
  let m := mField t
  let S := sField t
  let V := vField t
  let Y := siteValues (eField t) b m (qField t) z
  lt i (wordCount m V r) ⋏ neg (leftValue (xField t) m S V r i ≐ qzero) ⋏
    neg (rightValue Y m S V r i ≐ qzero)

theorem direction_survival (T D Z Q s : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (live : Γ ⊢[PRAAx] neg (directions T D Z Q ≐ qzero))
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let w := MinorSite.witness (actions T D Q) D Z Q
    Γ ⊢[PRAAx] survives (entry T s) (MinorSite.radix D s) (entry Z s) (MinorSite.count D s)
      (digit (retainedBase D Q) w s) := by
  let t := entry T s
  let r := MinorSite.count D s
  let i := digit (retainedBase D Q) (MinorSite.witness (actions T D Q) D Z Q) s
  have hl := setup_at T D Q s h hs
  have e := hl.andE₂
  have fit := fits_of_prefix _ _ _ _ _ _ e (MinorSite.valid_at _ _ _ ok hs)
  have p := direction_digit T D Z Q s h ok live hs
  have count : Γ ⊢[PRAAx] retainedSize D s ≐ wordCount (mField t) (vField t) r := by
    refine Prf.eqTrans ?_ (prefix_count (eField t) (mField t) (sField t) (vField t) r)
    change _ ⊢[PRAAx] retainedFillingCount (MinorSite.diagram D s) r ≐
      retainedFillingCount (prefixDiagram (eField t) (mField t) (sField t) (vField t) r) r
    ipra_congr (retainedFillingCount (var 0) (var 1) : PTm 2)
      with [e,.eqRefl r] using [subst_retainedFillingCount]
  have hi := lt_congr (.eqRefl i) count p.andE₁
  refine .andI hi (.andI ?_ ?_)
  · have l := prefix_left (xField t) (eField t) _ (sField t) _ _ _ hi
    refine .impI (.impE p.andE₂.andE₁.wk (Prf.eqTrans ?_ (l.wk.eqTrans Prf.hyp0)))
    change _ ⊢[PRAAx] MinorSite.weight (entry (actions T D Q) s) (MinorSite.diagram D s) r i ≐
      MinorSite.weight (action t r) (prefixDiagram (eField t) (mField t) (sField t) (vField t) r) r i
    ipra_congr (MinorSite.weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(actions_at T D Q s hs).wk,e.wk,.eqRefl r,.eqRefl i] using [MinorSite.subst_weight]
  · have v := prefix_right (eField t) (MinorSite.radix D s) _ _ _ (entry Z s) _ _ _ _ hl.andE₁ fit hi
    refine .impI (.impE p.andE₂.andE₂.wk (Prf.eqTrans ?_ (v.eqSymm.wk.eqTrans Prf.hyp0)))
    change _ ⊢[PRAAx] TerminalFillingPolynomialProduct.fillingValue
      (entry (increasingPolynomials (MinorSite.diagram D s) r) i) (MinorSite.radix D s) r (entry Z s) ≐
      TerminalFillingPolynomialProduct.fillingValue
        (entry (increasingPolynomials (prefixDiagram (eField t) (mField t) (sField t) (vField t) r) r) i)
        (MinorSite.radix D s) r (entry Z s)
    ipra_congr (TerminalFillingPolynomialProduct.fillingValue
      (entry (increasingPolynomials (var 0) (var 1)) (var 2)) (var 3) (var 1) (var 4) : PTm 5)
      with [e.wk,.eqRefl r,.eqRefl i,.eqRefl (MinorSite.radix D s),.eqRefl (entry Z s)]
      using [TerminalFillingPolynomialProduct.subst_fillingValue,subst_entry,subst_increasingPolynomials]

theorem survival_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (let T := var 0
     let D := var 1
     let Z := var 2
     let Q := var 3
     let s := var 4
     let w := MinorSite.witness (actions T D Q) D Z Q
     setup T D Q ⟶ MinorSite.valid D Q ⟶ neg (directions T D Z Q ≐ qzero) ⟶ lt s Q ⟶
       survives (entry T s) (MinorSite.radix D s) (entry Z s) (MinorSite.count D s)
         (digit (retainedBase D Q) w s)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI
    (direction_survival _ _ _ _ _ Prf.hyp3 Prf.hyp2 Prf.hyp1 Prf.hyp0)))))

#print axioms direction_survival
#print axioms survival_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
