import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPrimePowerAddress
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.SumLemmas

/-! A dense Mangoldt index contributes once if it is a positive
power of the current prime, using the bounded exponent column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerCount

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ppI)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Signum (sg)
open TerminalGainPrimePowerAddress (delta)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (p j e : PTm n) := sg e*eqb (pw p e) j

ipra_subst address [sg,pw,subst_ap2,subst_eqb]

def body : PTm 2 := address (fstT (var 1)) (sndT (var 1)) (var 0)

theorem entry (p j e : PTm n) : Γ ⊢[PRAAx] inst2 body e (pairT p j) ≐ address p j e := by
  simp only [body,inst2,subst_address,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (address (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p j,snd_pair p j,.eqRefl e] using [subst_address]

theorem count (p j N : PTm n) (hp : Γ ⊢[PRAAx] le two p) (inside : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ap2 (sumF body) (binaryLength N) (pairT p j) ≐ ppI p j := by
  let L := binaryLength N
  let v := val p j
  let a := ppI p j
  let oneBody : PTm 2 := one
  have scale : Γ ⊢[PRAAx] ap2 (sumF body) L (pairT p j) ≐
      a*ap2 (sumF (dB oneBody)) L (pairT v zero) := by
    apply sum_scale_bounded
    ipra_enter [_range] with [hp]
    let e : PTm (n+1) := var 0
    let p' := Syn.shift p
    let j' := Syn.shift j
    have shiftedV : Syn.subst (fun i => var i.succ) v = val p' j' := by
      simp only [v,p',j',Syn.shift,val,Search.mu,subst_ap2,subst_pairT,PTm.subst_succ]
    have shiftedA : Syn.subst (fun i => var i.succ) a = ppI p' j' := by
      simp only [a,ppI,Syn.shift,PTm.subst_mul,sg,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
        subst_eqb,pw,subst_ap2,val,Search.mu,subst_pairT,p',j']
    rw [inst2_dB,shiftedV,shiftedA]
    let Δ := lt e (Syn.shift L)::Γ.map Fm.shift
    have swap : Δ ⊢[PRAAx] eqb e (val p' j') ≐ eqb (val p' j') e := by
      unfold eqb
      exact congrMonus (.eqRefl _) (add_comm _ _)
    have read := swap.eqTrans (Common.congrEqb (fst_pair (val p' j') zero).eqSymm (.eqRefl e))
    simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero]
    change Δ ⊢[PRAAx] inst2 body e (pairT p' j') ≐
      ppI p' j'*(eqb (fstT (pairT (val p' j') zero)) e*one)
    exact (entry p' j' e).eqTrans ((delta p' j' e hp).eqTrans
      (congrMul (.eqRefl _) (read.eqTrans (Common.mul_one_right _).eqSymm)))
  refine scale.eqTrans (.orE (lt_or_le v L) ?_ ?_)
  · ipra_branch live
    have hit := sum_delta (x := zero) oneBody live
    simp only [oneBody,inst2,one,PTm.subst_succ,PTm.subst_zero] at hit
    exact (congrMul (.eqRefl a) hit).eqTrans (Common.mul_one_right a)
  · ipra_branch outside with [hp,inside]
    have far := le_trans (binary_length_correct N).andE₁
      (le_trans (pw_le_pw_exp Common.one_le_two outside) (pw_le_pw v hp))
    have off : le L v::Γ ⊢[PRAAx] a ≐ zero :=
      mul_eq_zero_of_right (eqb_zero_of_gt (lt_of_lt_of_le inside far))
    exact (mul_eq_zero_of_left off).eqTrans off.eqSymm

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerCount
