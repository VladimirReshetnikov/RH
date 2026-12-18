import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Finite prime support of a quotient of two positive fractions

For integral A/B, only the numerator of C/D can introduce a
denominator in (A/B)/(C/D). A factorial through C therefore
clears all remaining primes in the quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalValueClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (divides_factorial)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_mul')
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D m k : PTm n}

theorem ratio_support (hb : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one C)
    (div : Γ ⊢[PRAAx] dvd B A) (tail : Γ ⊢[PRAAx] dvd C (D*pw (fact m) k)) :
    Γ ⊢[PRAAx] dvd (B*C) (A*D*pw (fact m) k) := by
  have f := eq_of_dvd' (Common.pos_of_one_le hb) div
  have g := eq_of_dvd' (Common.pos_of_one_le hc) tail
  refine dvd_of_eq' (w := quo A B*quo (D*pw (fact m) k) C)
    (Common.pos_of_one_le (Common.one_le_mul _ _ hb hc)) ?_
  exact (mul_assoc _ _ _).eqTrans ((congrMul f g).eqTrans (by ipra_ring))

theorem ratio_support_of_le (D : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (div : Γ ⊢[PRAAx] dvd B A) (small : Γ ⊢[PRAAx] le C m) :
    Γ ⊢[PRAAx] dvd (B*C) (A*D*pw (fact m) one) := by
  apply ratio_support hb hc div
  exact dvd_congr ((mul_comm (fact m) D).eqTrans (congrMul (.eqRefl D) (pw_one _).eqSymm))
    (dvd_mul' (Common.pos_of_one_le hc) D (divides_factorial m C small hc))

#print axioms ratio_support
#print axioms ratio_support_of_le

end LeanProofs.IPRA.Analysis.RationalValueClearing
