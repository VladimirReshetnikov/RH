import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPrimes
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # A finite separation test for a rational matrix

Every denominator of a cell of P is at most the successor of the code P.
An entry closer to zero than the reciprocal of this bound must represent
zero. The test applies to unreduced entries and to empty rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDeterminantPrimeIntegral (denominator_bound)
open RationalDivision (rationalEq_zero_of_zabs_eq_zero rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (embed subst_embed embed_equal scalarZero bounded_embed_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q r s B T i j : PTm n}

def smallRow (P i s B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    bounded (embed (cell (Syn.shift P) (Syn.shift i) (var 0))) (Syn.shift B) (Syn.shift T))

def smallEntries (P r s B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    smallRow (Syn.shift P) (var 0) (Syn.shift s) (Syn.shift B) (Syn.shift T))

ipra_subst smallRow [Syn.shift_subst,Syn.subst_shift,subst_bounded,subst_embed,subst_cell]
ipra_subst smallEntries [Syn.shift_subst,Syn.subst_shift,subst_smallRow]

theorem smallEntries_at (h : Γ ⊢[PRAAx] smallEntries P r s B T)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] bounded (embed (cell P i j)) B T := by
  ipra_elim h at i with [hi] using [smallEntries,subst_smallRow]
    at j with [hj] using [smallRow,subst_bounded,subst_embed,subst_cell]

theorem smallEntries_congr (e : Γ ⊢[PRAAx] matEq P Q r s)
    (h : Γ ⊢[PRAAx] smallEntries P r s B T) :
    Γ ⊢[PRAAx] smallEntries Q r s B T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [e,h] using [subst_matEq,subst_smallEntries,subst_bounded,subst_embed,subst_cell]
  exact bound_congr (embed_equal _ _ (matEq_at e hi hj)) (.eqRefl _) (.eqRefl _)
    (smallEntries_at h hi hj)

theorem cell_zero_of_gap (hT : Γ ⊢[PRAAx] lt (B*succ P) T)
    (h : Γ ⊢[PRAAx] bounded (embed (cell P i j)) B T) :
    Γ ⊢[PRAAx] rationalEq (cell P i j) scalarZero := by
  have pos := le_trans (Common.one_le_succ _) hT
  have cap := (bounded_embed_iff _ _ pos).iffMp h
  have strict := lt_of_le_of_lt (le_trans cap (mul_le_mul_left B (denominator_bound P i j))) hT
  exact rationalEq_zero_of_zabs_eq_zero (Order.eq_zero_of_lt_one
    (Order.lt_of_mul_lt_mul_right (lt_congr (.eqRefl _) (one_mul T).eqSymm strict)))

theorem matEq_zero_of_smallEntries (hT : Γ ⊢[PRAAx] lt (B*succ P) T)
    (h : Γ ⊢[PRAAx] smallEntries P r s B T) :
    Γ ⊢[PRAAx] matEq P (zeroMat r s) r s := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hT,h] using [subst_smallEntries,subst_zeroMat,subst_cell,subst_rationalEq]
  exact rationalEq_trans (cell_zero_of_gap hT (smallEntries_at h hi hj))
    (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)

theorem matEq_zero_of_gap (h : Γ ⊢[PRAAx] smallEntries P r s B (succ (B*succ P))) :
    Γ ⊢[PRAAx] matEq P (zeroMat r s) r s :=
  matEq_zero_of_smallEntries (le_refl (succ (B*succ P))) h

#print axioms smallEntries_at
#print axioms smallEntries_congr
#print axioms cell_zero_of_gap
#print axioms matEq_zero_of_smallEntries
#print axioms matEq_zero_of_gap

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
