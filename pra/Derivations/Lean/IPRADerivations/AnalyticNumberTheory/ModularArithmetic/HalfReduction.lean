import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Halving commutes with reduction between odd moduli -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplication by two is injective on residues modulo an odd integer. -/
theorem cancel_two_mod (p x y : PTm n) (hp : Γ ⊢[PRAAx] le one p) (op : Γ ⊢[PRAAx] rem p two ≐ one)
    (h : Γ ⊢[PRAAx] rem (two * x) p ≐ rem (two * y) p) :
    Γ ⊢[PRAAx] rem x p ≐ rem y p := by
  have undo (z : PTm n) : Γ ⊢[PRAAx] rem (halfUnit p * (two * z)) p ≐ rem z p :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] halfUnit p * (two * z) ≐ two * halfUnit p * z)
      (.eqRefl p)).eqTrans (twice_half_mul p z hp op)
  exact (undo x).eqSymm.eqTrans ((rem_mul_congr_both (Common.pos_of_one_le hp) (.eqRefl _) h).eqTrans (undo y))

theorem half_reduction (p Q : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (op : Γ ⊢[PRAAx] rem p two ≐ one) (oQ : Γ ⊢[PRAAx] rem Q two ≐ one) :
    Γ ⊢[PRAAx] rem (halfUnit Q) p ≐ rem (halfUnit p) p := by
  have pos := Common.pos_of_one_le hp
  have reduce (z : PTm n) : Γ ⊢[PRAAx] rem (rem z Q) p ≐ rem z p :=
    Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv)
  refine cancel_two_mod p _ _ hp op ?_
  exact (reduce _).eqSymm.eqTrans ((congrAp2 remF (twice_half_mod Q hQ oQ) (.eqRefl _)).eqTrans
    ((reduce one).eqTrans (twice_half_mod p hp op).eqSymm))

#print axioms cancel_two_mod
#print axioms half_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
