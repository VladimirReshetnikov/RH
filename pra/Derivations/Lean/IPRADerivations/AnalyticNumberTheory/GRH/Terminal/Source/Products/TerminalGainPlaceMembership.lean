import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.SingleIndexSums

/-! The original selected-place bit is the exact sum of its
entry occurrences for a distinct place list. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceMembership

open_ipra
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Analysis.Products
open LeanProofs.IPRA.Signum (sg_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB ex_cases ex_elim ex_none allB wit)
open TerminalOriginalPrimeGain (selected)
open private visit from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem visit_at (places τ i : PTm n) :
    Γ ⊢[PRAAx] inst2 visit i (pairT places τ) ≐ eqb (entry places i) τ := by
  ipra_eval [visit,subst_entry]

def distinct (places : PTm n) : Fm PTm n :=
  let t := Syn.shift (Syn.shift places)
  .all (.all (lt (var 1) (length t) ⟶ lt (var 0) (length t) ⟶
    (entry t (var 1) ≐ entry t (var 0)) ⟶ (var 1 ≐ var 0)))

ipra_subst distinct [Syn.subst_shift,Syn.shift_subst,subst_entry,length,subst_ap1]

private theorem distinct_at {places i j : PTm n}
    (inj : Γ ⊢[PRAAx] distinct places) (hi : Γ ⊢[PRAAx] lt i (length places))
    (hj : Γ ⊢[PRAAx] lt j (length places)) (e : Γ ⊢[PRAAx] entry places i ≐ entry places j) :
    Γ ⊢[PRAAx] i ≐ j := by
  ipra_elim inj at i using [distinct, subst_entry, length, subst_ap1, Syn.subst_up_shift]
    at j with [hi, hj, e] using [subst_entry, length, subst_ap1]

def hitBit (places τ : PTm n) := exB visit (length places) (pairT places τ)

ipra_subst hitBit [exB,allB,length,subst_ap1,subst_ap2]

/-- Each original list member sets the selected-place bit. -/
theorem selected_at (places τ i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length places))
    (hit : Γ ⊢[PRAAx] entry places i ≐ τ) : Γ ⊢[PRAAx] selected places τ ≐ one :=
  Common.sg_of_one_le (le_congr ((visit_at places τ i).eqTrans (eqb_of_eq hit)) (.eqRefl _)
    (sum_term_le visit hi))

/-- Distinct entries count the selected-place bit exactly. -/
theorem exact_count (places τ : PTm n) (inj : Γ ⊢[PRAAx] distinct places) :
    Γ ⊢[PRAAx] ap2 (sumF visit) (length places) (pairT places τ) ≐ selected places τ := by
  let N := length places
  let z := pairT places τ
  have branches : Γ ⊢[PRAAx] hitBit places τ ≐ zero ⋎ hitBit places τ ≐ one := ex_cases visit N z
  refine .orE branches ?_ ?_
  · ipra_branch absent
    let Δ := (hitBit places τ ≐ zero)::Γ
    have total : Δ ⊢[PRAAx] ap2 (sumF visit) N z ≐ zero := by
      refine sum_zero_of_bounded visit z N ?_
      ipra_enter [inside] with [absent] using [N,z,subst_hitBit,length,subst_ap1]
      exact ex_none visit absent inside
    exact total.eqTrans (((Common.congrSg total).eqTrans sg_zero).eqSymm)
  · ipra_branch present with [inj]
    let Δ := (hitBit places τ ≐ one)::Γ
    let j := wit visit N z
    have hit := ex_elim visit present
    have live : Δ ⊢[PRAAx] lt j N := hit.andE₁
    have found : Δ ⊢[PRAAx] entry places j ≐ τ := eq_of_eqb_ne (.impI
      (hit.andE₂.wk.impE ((visit_at places τ j).wk.eqTrans Prf.hyp0)))
    refine Prf.eqTrans ?_ (selected_at places τ j live found).eqSymm
    refine (sum_supported_at visit live ?_).eqTrans ((visit_at places τ j).eqTrans (eqb_of_eq found))
    ipra_enter [inside,different] with [inj,live,found] using [N,z,length,subst_entry,subst_distinct]
    ipra_scope i _ _ shifting [places,τ,j]
    refine (visit_at places' τ' i).eqTrans (eqb_of_ne ?_)
    ipra_enter [equal] with [inj,live,inside,found,different]
    exact different.impE (distinct_at inj live inside (found.eqTrans equal.eqSymm))

#print axioms exact_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceMembership
