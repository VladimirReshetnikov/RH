import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentLocal

/-! At a positive spacing the two tests for remainder and quotient
reduce to a single comparison with the spaced exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorLift (left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem indicator_eq (W l j : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] indicator W l j ≐ eqb l (W * j) := by
  ipra_cases (eq_or_ne l (W*j)) as [hit,off] with [hW]
  · have pair := div_mod_unique_at (Common.pos_of_one_le hW)
      (hit.eqTrans (add_zero _).eqSymm) hW
    exact (congrMul (eqb_of_eq pair.andE₂) (eqb_of_eq pair.andE₁)).eqTrans
      ((one_mul _).eqTrans (eqb_of_eq hit).eqSymm)
  refine Prf.eqTrans ?_ (eqb_of_ne off).eqSymm
  ipra_cases (eq_or_ne (rem l W) zero) as [clear,skip] with [off,hW]
  · have miss : (rem l W ≐ zero) :: neg (l ≐ W*j) :: Γ ⊢[PRAAx] neg (quo l W ≐ j) := by
      refine .impI (off.wk.impE ?_)
      exact (div_mod_at (Common.pos_of_one_le hW.wk)).andE₁.eqTrans
        ((congrAdd (congrMul (.eqRefl W) Prf.hyp0) clear.wk).eqTrans (add_zero _))
    exact (congrMul (.eqRefl _) (eqb_of_ne miss)).eqTrans (mul_zero _)
  · exact (congrMul (eqb_of_ne skip) (.eqRefl _)).eqTrans (zero_mul _)

theorem row_digit (p J c F w U b e s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le F (succ U))
    (hj : Γ ⊢[PRAAx] le (digit b e s) U) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.rowSumBody coupled) s
      (pairT (succ U) (pairT (left p J c F w U) (pairT b e))) ≐
        visibleNat (eqb (digit F w s) (siteWeight p J c s * digit b e s)) := by
  have hW : Γ ⊢[PRAAx] le one (siteWeight p J c s) := pw_one_le hp _
  have h := Common.le_of_lt_succ (lt_of_lt_of_le (tuple_digit_bound F w s hF) hU)
  have bound := le_trans (Division.quo_le_self (Common.pos_of_one_le hW)) h
  exact (GaussianRationalFubini.row_sum_at _ _ _ _).eqTrans ((site p J c F w U b e s hj bound).eqSymm.eqTrans
    (visible_congr (indicator_eq _ _ _ hW)))

#print axioms indicator_eq
#print axioms row_digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
