import IPRADerivations.Analysis.Polynomials.Products.RationalAddressPrefix
import IPRADerivations.Foundations.DivisionBounds

/-! # Address bounds for a stack of rectangular coefficient tables

An address uses the column index first, then the row, then the
table number. Each of the three indices is in range whenever the
flattened index is in range, including for empty rectangles. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAddressScale

open_ipra
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {L M y d h k u i j t : PTm n}

theorem address_indices (hu : Γ ⊢[PRAAx] lt u (d*h*k)) :
    let v := quo u k
    Γ ⊢[PRAAx] lt (quo v h) d ⋏ lt (rem v h) h ⋏ lt (rem u k) k := by
  have a := rectangle_bounds _ _ _ hu
  have b := rectangle_bounds _ _ _ a.andE₁
  exact .andI b.andE₁ (.andI b.andE₂ a.andE₂)

theorem inRange_mono (inc : Γ ⊢[PRAAx] le (length L) (length M))
    (hL : Γ ⊢[PRAAx] inRange f L y d h k) : Γ ⊢[PRAAx] inRange f M y d h k := by
  unfold inRange
  ipra_enter [hu] with [inc,hL] using [subst_length,subst_inRange,subst_address]
  exact lt_of_lt_of_le (inRange_at hL hu) inc

theorem inRange_cell (hL : Γ ⊢[PRAAx] inRange f L y d h k)
    (ht : Γ ⊢[PRAAx] lt t d) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] lt (cell (inst2 f t y) i j) (length L) := by
  have a := BlockSum.qr_block (i := t*h+i) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) hj
  have b := BlockSum.qr_block (i := t) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)) hi
  have read := inRange_at hL (Order.mul_add_lt_mul (Order.mul_add_lt_mul ht hi) hj)
  dsimp only [address] at read
  ipra_rw [a.andE₁,a.andE₂,b.andE₁,b.andE₂] at read using [subst_cell,subst_inst2]
  exact read

#print axioms address_indices
#print axioms inRange_mono
#print axioms inRange_cell

end LeanProofs.IPRA.Analysis.RationalAddressScale
