import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.PrimePowerAddress
import IPRADerivations.Core.Fubini
import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.EulerProduct

/-!
# Counting positive powers below a cutoff

For `j < N`, summing the indicators of `j = p^e` over positive exponents
below `binaryLength N` gives the support indicator `ppI p j`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCount

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eqb_comm')
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ppI)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)
open LeanProofs.IPRA.Signum (sg)
open PrimePowerAddress (delta)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (p j e : PTm n) := sg e*eqb (pw p e) j

ipra_subst address [sg,pw,subst_ap2,subst_eqb]

def body : PTm 2 := address (fstT (var 1)) (sndT (var 1)) (var 0)

theorem entry (p j e : PTm n) : Γ ⊢[PRAAx] inst2 body e (pairT p j) ≐ address p j e := by
  ipra_eval [body,subst_address]

theorem count (p j N : PTm n) (hp : Γ ⊢[PRAAx] le two p) (inside : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ap2 (sumF body) (binaryLength N) (pairT p j) ≐ ppI p j := by
  let L := binaryLength N
  let v := val p j
  let a := ppI p j
  refine (sum_congr_bounded body (dB (var 1)) (pairT p j) (pairT v a) L ?_).eqTrans ?_
  · ipra_enter [_range] with [hp] using [v,a,ppI,sg,pw,val,Search.mu,subst_ap2,subst_pairT,subst_eqb]
    let p' := Syn.shift p
    let j' := Syn.shift j
    let e : PTm (n+1) := var 0
    refine (entry p' j' e).eqTrans ((delta p' j' e hp).eqTrans ((mul_comm _ _).eqTrans ?_))
    rw [inst2_dB]
    simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
    exact congrMul ((eqb_comm' e (val p' j')).eqTrans
      (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl e))) (snd_pair _ _).eqSymm
  · refine .orE (lt_or_le v L) ?_ ?_
    · exact sum_delta (var 1) Prf.hyp0
    · ipra_branch outside with [hp,inside]
      have far := le_trans (binary_length_correct N).andE₁
        (le_trans (pw_le_pw_exp Common.one_le_two outside) (pw_le_pw v hp))
      exact (sum_delta_zero (var 1) outside).eqTrans
        (mul_eq_zero_of_right (eqb_zero_of_gt (lt_of_lt_of_le inside far))).eqSymm

#print axioms count

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCount

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerCount
export LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCount
  (address subst_address body entry count)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerCount
