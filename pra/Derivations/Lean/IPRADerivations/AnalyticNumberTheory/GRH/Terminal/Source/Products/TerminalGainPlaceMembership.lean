import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.SpecializeTactic

/-! The original selected-place bit is the exact sum of its
entry occurrences for a distinct place list. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceMembership

open_ipra
open LeanProofs.IPRA.Analysis.Products
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (eq_of_eqb_ne)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB ex_cases ex_elim ex_none allB wit)
open TerminalOriginalPrimeGain (selected)
open private visit from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem visit_at (places τ i : PTm n) :
    Γ ⊢[PRAAx] inst2 visit i (pairT places τ) ≐ eqb (entry places i) τ := by
  simp only [visit,inst2,subst_eqb,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply Common.congrEqb _ (snd_pair places τ)
  ipra_congr (entry (var 0) (var 1) : PTm 2) with [fst_pair places τ,.eqRefl i] using [subst_entry]

def distinct (places : PTm n) : Fm PTm n :=
  let t := Syn.shift (Syn.shift places)
  .all (.all (lt (var 1) (length t) ⟶ lt (var 0) (length t) ⟶
    (entry t (var 1) ≐ entry t (var 0)) ⟶ (var 1 ≐ var 0)))

ipra_subst distinct [Syn.subst_shift,Syn.shift_subst,subst_entry,length,subst_ap1]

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
      let Ξ := lt (var 0) (length (Syn.shift places))::Δ.map Fm.shift
      have noHit : Ξ ⊢[PRAAx] hitBit (Syn.shift places) (Syn.shift τ) ≐ zero := by
        simpa only [Ξ,Δ,Fm.shift,Syn.shift,List.map_cons,Fm.subst_eq,subst_hitBit,PTm.subst_zero,length] using absent
      exact ex_none visit noHit inside
    exact total.eqTrans (((Common.congrSg total).eqTrans sg_zero).eqSymm)
  · ipra_branch present with [inj]
    let Δ := (hitBit places τ ≐ one)::Γ
    let j := wit visit N z
    have hit := ex_elim visit present
    have live : Δ ⊢[PRAAx] lt j N := hit.andE₁
    have found : Δ ⊢[PRAAx] entry places j ≐ τ := eq_of_eqb_ne (.impI
      (hit.andE₂.wk.impE ((visit_at places τ j).wk.eqTrans Prf.hyp0)))
    let oneBody : PTm 2 := one
    have fold := sum_congr_bounded (Γ := Δ) visit (dB oneBody) z (pairT j zero) N (by
      ipra_enter [inside] with [inj,live,found] using [N,z,length,subst_fstT,subst_entry,subst_distinct]
      let i : PTm (n+1) := var 0
      let j' := Syn.subst (fun k => var k.succ) j
      let places' := Syn.subst (fun k => var k.succ) places
      let τ' := Syn.subst (fun k => var k.succ) τ
      let Ξ := lt i (length places')::Δ.map Fm.shift
      rw [inst2_dB]
      simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero]
      refine (visit_at places' τ' i).eqTrans ?_
      have injective : Ξ ⊢[PRAAx] distinct places' := by
        simpa only [Ξ,Δ,Fm.shift,Syn.shift,List.map_cons,Fm.subst_eq,subst_hitBit,PTm.subst_succ,PTm.subst_zero,i,length,places'] using inj
      have forward : Ξ ⊢[PRAAx] (entry places' i ≐ τ') ⟶ (i ≐ j') := by
        ipra_enter [equal] with [injective,inside,live,found]
        have same := equal.eqTrans found.eqSymm
        ipra_specialize injective at i as distinctAt using [distinct,subst_entry,length,subst_ap1,
          Syn.subst_up_shift,Syn.subst_inst_shift]
        ipra_specialize distinctAt at j' as index with [inside,live,same] using [subst_entry,length,subst_ap1,
          Syn.subst_inst_shift]
        exact index
      have backward : Ξ ⊢[PRAAx] neg (entry places' i ≐ τ') ⟶ neg (i ≐ j') := by
        ipra_enter [different,index] with [found]
        apply different.impE
        refine Prf.eqTrans ?_ found
        ipra_congr (entry (var 0) (var 1) : PTm 2) with [.eqRefl places',index] using [subst_entry]
      refine (Permutation.eqb_swap backward forward).eqTrans ?_
      have commute : Ξ ⊢[PRAAx] eqb i j' ≐ eqb j' i := by
        unfold eqb
        exact congrMonus (.eqRefl _) (add_comm _ _)
      exact commute.eqTrans ((Common.congrEqb (fst_pair j' zero).eqSymm (.eqRefl i)).eqTrans
        (Common.mul_one_right _).eqSymm))
    have hitOne := sum_delta (x := zero) oneBody live
    simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero] at hitOne
    exact (fold.eqTrans hitOne).eqTrans (selected_at places τ j live found).eqSymm

#print axioms exact_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceMembership
