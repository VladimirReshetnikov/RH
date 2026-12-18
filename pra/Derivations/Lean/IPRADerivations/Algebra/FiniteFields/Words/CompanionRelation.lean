import IPRADerivations.Algebra.FiniteFields.Words.MultiplicationMatrix
import IPRADerivations.Algebra.PolynomialWords.MonicRemainder

/-! # Recovering the defining polynomial from a companion matrix

The last row is the class of X^d. Negating its coefficients recovers
the lower word, including when the polynomial has degree one. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.Annihilator (point point_step room)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle (row row_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H K : PTm n}

theorem companion_last (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] row p d d (companionMatrix p d H) (pred d) ≐
      pneg p (d+monus (width d) d) H := by
  have a := Common.pos_of_one_le h.andE₂.andE₁
  have b := Common.pred_lt a
  have e := point_step h (le_refl d) b
  have c := rmod_low (base h) h.andE₂.andE₂.andE₁ (fits d) (monomial_lt h b)
  have u : Γ ⊢[PRAAx] xw p (succ (pred d)) ≐ pw p d := by
    ipra_rw [a.eqSymm] using [subst_xw]
    exact (zero_add _).eqTrans (one_mul _)
  refine (matrix_row _ h b).eqTrans ((comm h _ _).eqTrans ?_)
  ipra_rw [c] at e using [subst_mul]
  exact e.eqSymm.eqTrans ((rmod_congr_arg u).eqTrans (MonicProjection.monic_remainder _ _ _ _
    (base h) (Common.one_le_monus_of_lt _ _ (room d)) h.andE₂.andE₂.andE₁))

theorem companion_injective (h : Γ ⊢[PRAAx] valid p d H) (k : Γ ⊢[PRAAx] valid p d K)
    (e : Γ ⊢[PRAAx] companionMatrix p d H ≐ companionMatrix p d K) :
    Γ ⊢[PRAAx] H ≐ K := by
  have r := (companion_last h).eqSymm.eqTrans ((row_eq p d d (pred d) e).eqTrans (companion_last k))
  have b := pw_le_pw_exp (pos h) (le_add_right d (monus (width d) d))
  exact (pneg_neg _ _ _ (pos h) (lt_of_lt_of_le h.andE₂.andE₂.andE₁ b)).eqSymm.eqTrans
    ((four_congr smulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) r).eqTrans
      (pneg_neg _ _ _ (pos h) (lt_of_lt_of_le k.andE₂.andE₂.andE₁ b)))

#print axioms companion_injective

end LeanProofs.IPRA.Algebra.FiniteFields
