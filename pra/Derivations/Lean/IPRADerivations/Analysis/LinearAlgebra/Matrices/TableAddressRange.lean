import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableAddress
import IPRADerivations.Foundations.FiniteSetCoproducts

/-! # Decoding addresses in a rectangular segment

Subtract the offset, then divide by the row width. The range assumption
already excludes an empty rectangle. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TableAddress

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.FiniteSetCoproducts (monus_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o h k j : PTm n}

theorem decode_address (lo : Γ ⊢[PRAAx] le o j) (hi : Γ ⊢[PRAAx] lt j (o+h*k)) :
    let a := monus j o
    Γ ⊢[PRAAx] lt (quo a k) h ⋏ lt (rem a k) k ⋏
      cell (addresses o h k) (quo a k) (rem a k) ≐ j := by
  intro a
  have ha : Γ ⊢[PRAAx] lt a (k*h) := lt_congr (.eqRefl _) (mul_comm h k) (monus_lt lo hi)
  have hk := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ha))
  have qr := div_mod_at (x := a) hk
  have row := Division.quo_lt_of_lt_mul hk ha
  refine .andI row (.andI qr.andE₂ ((address_at o row qr.andE₂).eqTrans ?_))
  exact (congrAdd (.eqRefl _) ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans qr.andE₁.eqSymm)).eqTrans
    (eq_add_of_le lo).eqSymm

#print axioms decode_address

end LeanProofs.IPRA.Analysis.TableAddress
