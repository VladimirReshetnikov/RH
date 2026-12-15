import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Foundations.ChineseRemainder

/-! Inverse residues return to one at the same exponents. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b i : PTm n}

theorem inverse_power_one (hp : Γ ⊢[PRAAx] le two p)
    (inv : Γ ⊢[PRAAx] rem (a * b) p ≐ one)
    (hit : Γ ⊢[PRAAx] rem (pw a i) p ≐ one) :
    Γ ⊢[PRAAx] rem (pw b i) p ≐ one := by
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp)
  have u := (Division.div_mod_of_lt pos (show Γ ⊢[PRAAx] lt one p from hp)).andE₂
  refine (congrAp2 remF (one_mul _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (DiophantineNumberTheory.ModularCertificate.rem_mul_congr2 pos (u.eqTrans hit.eqSymm) (.eqRefl _)).eqTrans ?_
  refine (congrAp2 remF (pw_mul_bases a b i).eqSymm (.eqRefl _)).eqTrans ?_
  exact (Foundations.ChineseRemainder.rem_pow_congr pos (inv.eqTrans u.eqSymm) i).eqTrans
    ((congrAp2 remF (pw_base_one _) (.eqRefl _)).eqTrans u)

#print axioms inverse_power_one

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
