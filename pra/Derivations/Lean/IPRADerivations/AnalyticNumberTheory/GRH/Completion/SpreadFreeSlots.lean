import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPivotExtension
import IPRADerivations.Foundations.FilteredEnumeration

/-! Enumerate exactly the unpivoted coordinates in the suffix. The
selector returns a local coordinate less than s and the elimination
tag is read at the absolute position M plus that coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFreeSlots

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPivotHistoryCount (zeroBody zero_body_at)
open GaussianRationalRankNullityCriterion (finalHistory subst_finalHistory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open SpreadPivotExtension (freeCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def params (A R M s : PTm n) := pairT M (finalHistory A R (M+s))

def index (A R M s i : PTm n) := sel (offB zeroBody) i s (params A R M s)

ipra_subst params
ipra_subst index [sel,Foundations.BoundedReflection.wit]

theorem bit (A R M s i : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB zeroBody) i (params A R M s) ≐
      eqb (entry (finalHistory A R (M+s)) (M+i)) zero := by
  rw [← zero_body_at]
  exact inst2_offB_pair _ _ _ _

theorem cardinality (A R M s : PTm n) :
    Γ ⊢[PRAAx] rank (offB zeroBody) s (params A R M s) ≐ freeCount A R M s := by
  unfold rank freeCount
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_params,subst_finalHistory]
  rw [inst2_sgB]
  exact Common.monus_monus_of_le (le_congr (bit _ _ _ _ _).eqSymm (.eqRefl _)
    (Common.eqb_le_one _ _))

theorem selected (A R M s i : PTm n) (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s)) :
    Γ ⊢[PRAAx] lt (index A R M s i) s ⋏
      (entry (finalHistory A R (M+s)) (M+index A R M s i) ≐ zero) ⋏
      (rank (offB zeroBody) (index A R M s i) (params A R M s) ≐ i) := by
  have hit := sel_spec (offB zeroBody)
    (lt_congr (.eqRefl i) (cardinality _ _ _ _).eqSymm hi)
  refine .andI hit.andE₁ (.andI ?_ hit.andE₂.andE₂)
  refine .orE (eq_or_ne _ _) Prf.hyp0 ?_
  exact .botE _ (hit.andE₂.andE₁.wk.impE ((bit _ _ _ _ _).eqTrans (eqb_of_ne Prf.hyp0)))

theorem distinct (A R M s i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s)) (hj : Γ ⊢[PRAAx] lt j (freeCount A R M s))
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] neg (index A R M s i ≐ index A R M s j) := by
  have il := (selected _ _ _ _ _ hi).andE₂.andE₂
  have jl := (selected _ _ _ _ _ hj).andE₂.andE₂
  exact .impI (ne.wk.impE (il.wk.eqSymm.eqTrans
    ((congrAp2 _ Prf.hyp0 (.eqRefl _)).eqTrans jl.wk)))

#print axioms distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFreeSlots
