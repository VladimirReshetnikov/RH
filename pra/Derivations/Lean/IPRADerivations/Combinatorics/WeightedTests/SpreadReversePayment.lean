import IPRADerivations.Combinatorics.WeightedTests.SpreadMassStep

/-! # Lowering the common exponent in a mass comparison

An exponent excess of at most f m costs at most 16^(f m). The uniform
payment absorbs this factor together with the initial factor eight. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassStep (cost payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_payment (P Q b f m l g X J T : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] le l g) (gap : Γ ⊢[PRAAx] le g (l+f*m))
    (h : Γ ⊢[PRAAx] le (X*pw P g*T) (J*(pw Q g*(num 8*pw b f)))) :
    Γ ⊢[PRAAx] le (X*pw P l*T) (J*(pw Q l*(cost f m*pw b f))) := by
  have e := eq_add_of_le hl
  have excess : Γ ⊢[PRAAx] le (monus g l) (f*m) := by ipra_le! with [e,gap]
  apply Common.mul_cancel_le (pw_one_le hp (monus g l))
  refine le_trans (le_congr (by ipra_pow_eq with [e]) (.eqRefl _) h) ?_
  have tail := mul_le_mul_left (J*pw Q l*(num 8*pw b f)) (pw_le_pw (monus g l) hq)
  refine le_trans (le_congr (by ipra_pow_eq with [e]) (.eqRefl _) tail) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (J*pw Q l*pw b f*pw P (monus g l)) (payment f m _ hf hm excess))

theorem reverse_column (P Q b f m k i X J : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le Q (num 16*P))
    (hf : Γ ⊢[PRAAx] le one f) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] le (X*pw P (f*succ (k+i))*pw (fact (k+i)) f)
      (J*(pw Q (f*succ (k+i))*(num 8*pw b f)))) :
    Γ ⊢[PRAAx] le (X*pw P (f*k)*pw (fact (k+i)) f) (J*(pw Q (f*k)*(cost f m*pw b f))) :=
  reverse_payment P Q b f m (f*k) (f*succ (k+i)) X J _ hp hq hf
    (le_trans (Common.one_le_succ _) hi) (by ipra_le!) (by ipra_le 𝔞 f*sl hi) h

#print axioms reverse_payment
#print axioms reverse_column

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
