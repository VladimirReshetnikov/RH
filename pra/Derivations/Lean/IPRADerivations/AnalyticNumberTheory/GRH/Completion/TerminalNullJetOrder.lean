import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftProduct

/-! Below the homogeneous degree threshold the jet vanishes modulo one
more power of p than divides the scaled nonzero integer. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_not_dvd pw_pos')
open ValuationMul (val_mul p_pos)
open WeightedMangoldt (val_pw)
open TerminalJetDivisibility (degreeExponent degree_le_exponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem val_p_factor (p x w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] val p (pw p w*x) ≐ w+val p x :=
  (val_mul hp (pw_pos' (p_pos hp.andE₁) w) (Common.pos_of_one_le hx)).eqTrans
    (congrAdd (val_pw w hp.andE₁) (.eqRefl _))

theorem low_order (p x w d N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] le one x)
    (lo : Γ ⊢[PRAAx] lt (monus p one*(val p (pw p w*x)+N*L)) d) :
    Γ ⊢[PRAAx] le (succ (val p (pw p w*x))) (degreeExponent p L N d) ⋏
      neg (rem (pw p w*x) (pw p (succ (val p (pw p w*x)))) ≐ zero) := by
  have pos := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) w) hx
  have bound := degree_le_exponent p L N d hp.andE₁
  refine .andI ?_ (val_not_dvd hp.andE₁ (Common.pos_of_one_le pos))
  ipra_cases (lt_or_le (val p (pw p w*x)) (degreeExponent p L N d)) as [yes,no] with [bound,lo]
  · exact yes
  exact le_lt_absurd _ (le_trans bound (mul_le_mul_left _ (add_le_add_right _ no))) lo

#print axioms val_p_factor
#print axioms low_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
