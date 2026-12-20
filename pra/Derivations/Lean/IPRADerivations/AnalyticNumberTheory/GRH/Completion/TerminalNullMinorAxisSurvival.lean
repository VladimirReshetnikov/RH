import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisDigits

/-! At the digit selected by a nonzero direction product, both actual
Cauchy–Binet minor products are nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open MinorSite (localLeft)
open MinorSite (siteValues prefix_left)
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
  let i := digit (retainedBase D Q) (MinorSite.witness (actions T D Q) D Z Q) s
  have hl := setup_at T D Q s h hs
  have profile := matches_of_prefix _ _ _ _ _ _ hl.andE₂
  have p := direction_digit T D Z Q s h ok live hs
  have hi := lt_congr (.eqRefl i) (count_match _ _ _ _ _ _ profile) p.andE₁
  refine .andI hi (.andI ?_ ?_)
  · have l := prefix_left (xField t) (eField t) _ (sField t) _ _ _ hi
    refine .impI (.impE p.andE₂.andE₁.wk ?_)
    unfold localLeft
    ipra_rw [(actions_at T D Q s hs).wk,hl.andE₂.wk] using [MinorSite.subst_weight]
    exact l.wk.eqTrans Prf.hyp0
  · have v := match_right _ _ (MinorSite.radix D s) _ _ _ (entry Z s) _ _ _ _
      hl.andE₁ profile (MinorSite.valid_at D Q s ok hs) hi
    exact .impI (.impE p.andE₂.andE₂.wk (v.eqSymm.wk.eqTrans Prf.hyp0))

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
