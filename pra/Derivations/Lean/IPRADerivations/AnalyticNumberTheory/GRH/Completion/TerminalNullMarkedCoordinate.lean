import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedRow

/-! Separate the table row index from the exponent index. On an
occupied slot read the integer lift at that exponent, and set all other
coordinates to zero. The width may exceed the last occupied slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p F S H J b v B N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le L (pw b v)) (fit : Γ ⊢[PRAAx] le (pw p J*L) F)

include hp hb hl fit

theorem evaluate_row_inside (i l : PTm n) (slot : Γ ⊢[PRAAx] coefficientSlot (pw p J) L l) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (evaluateRow p F S H J b v B N L i) l ≐
      rem (integerLift q (cell B i (quo l (pw p J)))) q := by
  intro q
  have spaced := eval_spaced p F S H J b v i B N L hp hb hl fit
  exact (spaced_inside rowLiftWeight evalPower q F _ L _ l
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) fit spaced slot).eqTrans
      (congrAp2 remF (row_lift_weight p F S H J b v B N i _) (.eqRefl _))

theorem evaluate_row_outside (i l : PTm n) (atF : Γ ⊢[PRAAx] lt l F)
    (miss : Γ ⊢[PRAAx] neg (coefficientSlot (pw p J) L l)) :
    Γ ⊢[PRAAx] entry (evaluateRow p F S H J b v B N L i) l ≐ zero :=
  spaced_outside rowLiftWeight evalPower _ _ _ _ _ l (pw_one_le (le_trans Common.one_le_two hp.andE₁) J)
    atF (eval_spaced p F S H J b v i B N L hp hb hl fit) miss

theorem evaluate_rows_inside (A l : PTm n) (slot : Γ ⊢[PRAAx] coefficientSlot (pw p J) L l) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (evaluateRows p F S H J b v A B N L) l ≐
      rem (comboCoefficient q A B N (quo l (pw p J))) q := by
  intro q
  have spaced := eval_spaced p F S H J b v A B N L hp hb hl fit
  exact (spaced_inside evalWeight evalPower q F _ L _ l
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) fit spaced slot).eqTrans
      (congrAp2 remF (eval_weight p F S H J b v A B N _) (.eqRefl _))

theorem evaluate_rows_outside (A l : PTm n) (atF : Γ ⊢[PRAAx] lt l F)
    (miss : Γ ⊢[PRAAx] neg (coefficientSlot (pw p J) L l)) :
    Γ ⊢[PRAAx] entry (evaluateRows p F S H J b v A B N L) l ≐ zero :=
  spaced_outside evalWeight evalPower _ _ _ _ _ l (pw_one_le (le_trans Common.one_le_two hp.andE₁) J)
    atF (eval_spaced p F S H J b v A B N L hp hb hl fit) miss

#print axioms evaluate_row_inside
#print axioms evaluate_row_outside
#print axioms evaluate_rows_inside
#print axioms evaluate_rows_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
