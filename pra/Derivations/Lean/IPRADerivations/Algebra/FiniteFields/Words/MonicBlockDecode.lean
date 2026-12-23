import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangleDecode

/-! # Recovering entries over the monic quotient of a residue ring

The companion shift and the value on the constant basis element
determine each scalar multiplication matrix over a composite modulus.
Commutation with X therefore suffices to decode a linear map. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField (width fits)
open WordField.Annihilator (point room)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H r s i j x B Y : PTm n}

theorem point_lt_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] le one f)
    (hH : Γ ⊢[PRAAx] lt H (pw p f)) :
    Γ ⊢[PRAAx] lt (point p f H) (pw p f) :=
  rmod_lt hp hH (fits f) _ (full_lt_width hp (zero_lt_pw (le_trans Common.one_le_two hp) _)
    (lt_of_le_of_lt hf (room f)))

private theorem monic_shift (hp : Γ ⊢[PRAAx] le two p) (hH : Γ ⊢[PRAAx] lt H (pw p f))
    (hi : Γ ⊢[PRAAx] lt (succ i) f) :
    Γ ⊢[PRAAx] WordField.mul p f H (point p f H) (xw p i) ≐ xw p (succ i) := by
  have l := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] point p f H ≐ xw p one :=
    rmod_low hp hH (fits f) (full_lt_width hp (zero_lt_pw l one)
      (lt_of_le_of_lt (Order.lt_succ_of_le (zero_le i)) hi))
  ipra_rw [e] using [WordField.subst_mul]
  exact (rmod_congr_arg (xw_succ hp (le_trans hi (fits f)))).eqTrans
    (rmod_low hp hH (fits f) (full_lt_width hp (zero_lt_pw l _) hi))

theorem companion_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hH : Γ ⊢[PRAAx] lt H (pw p f)) :
    Γ ⊢[PRAAx] companion p f (companionMatrix p f H) := by
  unfold companion shiftRow
  ipra_enter [hi,hj] with [hp,hH] using [subst_entry,subst_companionMatrix]
  exact (matrix_entry_of_pos _ _ (le_trans Common.one_le_two hp) (le_of_lt hi) hj).eqTrans
    ((coef_congr (.eqRefl _) (monic_shift hp hH hi) (.eqRefl _)).eqTrans (monomial_digit _ _ hp))

theorem matrix_first_of_bounds (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] le one f)
    (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hx : Γ ⊢[PRAAx] lt x (pw p f)) :
    Γ ⊢[PRAAx] row p f f (multiplicationMatrix p f H x) zero ≐ x := by
  have l := le_trans Common.one_le_two hp
  refine (matrix_row_of_bounds _ hp hH hf).eqTrans ?_
  ipra_rw [xw_zero_eq] using [WordField.subst_mul]
  exact (rmod_congr_arg ((pmul_comm p (width f) x one l).eqTrans
    (pmul_one_left p _ x hp (lt_of_lt_of_le hx (pw_le_pw_exp l (fits f)))))).eqTrans
      (rmod_low hp hH (fits f) hx)

theorem monic_matrix_decode (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] le one f)
    (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hb : Γ ⊢[PRAAx] lt B (size p f f))
    (e : Γ ⊢[PRAAx] commutes p f (companionMatrix p f H) B) :
    Γ ⊢[PRAAx] multiplicationMatrix p f H (row p f f B zero) ≐ B := by
  have l := le_trans Common.one_le_two hp
  have hx := row_lt f f B zero l
  exact companion_unique l (companion_of_bounds hp hH) (fromRows_lt _ _ _ _ l) hb
    (matrix_commutes_of_bounds hp hH hx (point_lt_of_bounds hp hf hH)) e
    (matrix_first_of_bounds hp hf hH hx)

private theorem monic_block_decode (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] le one f)
    (hH : Γ ⊢[PRAAx] lt H (pw p f))
    (e : Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (dualBlocks p f H r) Y ≐
      mul p (f*r) (f*s) (f*s) Y (dualBlocks p f H s))
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p f r s (fieldRectangle p f H r s (fieldDecode p f r s Y)) i j ≐
      squareBlock p f r s Y i j := by
  have l := le_trans Common.one_le_two hp
  have hb : Γ ⊢[PRAAx] lt (companionMatrix p f H) (size p f f) := fromRows_lt _ _ _ _ l
  have comm := dual_block_commutes l hf hb e hi hj
  have a := monic_matrix_decode hp hf hH (transpose_lt _ _ _ l) comm
  refine (fieldRectangle_block_of_bounds _ _ l hf hi hj).eqTrans ?_
  ipra_rw [fieldDecode_at f Y l hi hj] using [subst_transpose,subst_multiplicationMatrix]
  exact (transpose_eq _ _ _ a).eqTrans (transpose_transpose l (squareBlock_lt _ _ _ _ _ _ l))

theorem monic_rectangle_decode (hp : Γ ⊢[PRAAx] le two p) (hf : Γ ⊢[PRAAx] le one f)
    (hH : Γ ⊢[PRAAx] lt H (pw p f)) (hy : Γ ⊢[PRAAx] lt Y (size p (f*r) (f*s)))
    (e : Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*s) (dualBlocks p f H r) Y ≐
      mul p (f*r) (f*s) (f*s) Y (dualBlocks p f H s)) :
    Γ ⊢[PRAAx] fieldRectangle p f H r s (fieldDecode p f r s Y) ≐ Y := by
  have l := le_trans Common.one_le_two hp
  refine ext_squareBlocks l hf (fieldRectangle_lt_of_pos _ _ _ _ _ l) hy ?_
  unfold agreeSquareBlocks agreeSquareRow
  ipra_enter [hi,hj] with [hp,hf,hH,e] using [subst_mul,subst_dualBlocks,
    subst_squareBlock,subst_fieldRectangle,subst_fieldDecode]
  exact monic_block_decode hp hf hH e hi hj

#print axioms companion_of_bounds
#print axioms matrix_first_of_bounds
#print axioms monic_matrix_decode
#print axioms monic_rectangle_decode

end LeanProofs.IPRA.Algebra.FiniteFields
