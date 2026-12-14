import IPRADerivations.Core.SubstCommand
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # Natural exponents for a shifted character

The offset m − (a mod m) represents −a modulo m. It equals m
when a is a multiple of m, including at modulus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def characterIndex (m j a : PTm n) := j + monus m (rem a m)
ipra_subst characterIndex [rem]

theorem character_index_period (m j a : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rem (a + characterIndex m j a) m ≐ rem j m := by
  have pos := Common.pos_of_one_le hm
  have div := div_mod_at (x := a) pos
  have eq : Γ ⊢[PRAAx] a + characterIndex m j a ≐ j + m * succ (quo a m) := by
    unfold characterIndex
    ipra_lc natEq div.andE₁ - natEq (eq_add_of_le (le_of_lt div.andE₂))
  exact (congrAp2 remF eq (.eqRefl _)).eqTrans (Division.div_mod_add_mul pos).andE₂

theorem character_index_eq (m j a : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ((rem (characterIndex m j a) m ≐ zero) ⟶ (rem j m ≐ rem a m)) ⋏
      ((rem j m ≐ rem a m) ⟶ (rem (characterIndex m j a) m ≐ zero)) := by
  have pos := Common.pos_of_one_le hm
  have period := character_index_period m j a hm
  refine .andI (.impI (period.wk.eqSymm.eqTrans ?_)) (.impI ?_)
  · refine (rem_add_congr pos.wk (.eqRefl _) (Prf.hyp0.eqTrans (rem_zero m).eqSymm)).eqTrans ?_
    exact congrAp2 remF (add_zero _) (.eqRefl _)
  · exact (rem_of_balanced_add pos.wk (add_comm _ _) (zero_add _) (.eqRefl _)
      (period.wk.eqTrans Prf.hyp0)).eqTrans (rem_zero m)

#print axioms subst_characterIndex
#print axioms character_index_period
#print axioms character_index_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
