import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPairedSquares

/-! # Natural bounds for averages of nonnegative rational summands -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open RationalFiniteSum (sum sum_ext termwiseEq subst_term)
open RationalSumLinearity (scaled_term sum_homogeneous)
open RationalSumConstants (sum_nat_codes)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_order)
open RationalArgmin (rationalEq subst_rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_refl
  multiply_rationalEq_congr reciprocal positive_nonzero multiply_reciprocal_right
  multiply_one_left rationalEq_recode)
open RationalNaturalProducts (multiply_interchange)
open RationalEnergyComparison (cancel_scale)
open RationalOrthogonalBasis (positive_of_le_pos)
open private positive_natCode_one from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clears (F w : PTm 2) (D N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (multiply (natCode (Syn.shift D)) (inst2 F (var 0) (Syn.shift x)))
      (natCode (inst2 w (var 0) (Syn.shift y))))

ipra_subst clears [Syn.shift_subst,Syn.subst_shift]

theorem clears_at {F w : PTm 2} {D N x y i : PTm n}
    (h : Γ ⊢[PRAAx] clears F w D N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode D) (inst2 F i x)) (natCode (inst2 w i y)) := by
  ipra_elim h at i with [hi] using [clears,subst_rationalEq,subst_multiply,subst_natCode,subst_inst2]

theorem cleared_sum {F w : PTm 2} {D N x y : PTm n}
    (h : Γ ⊢[PRAAx] clears F w D N x y) :
    Γ ⊢[PRAAx] multiply (natCode D) (sum F N x) ≐ natCode (ap2 (sumF w) N y) := by
  refine (sum_homogeneous F N (natCode D) x).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (sum_nat_codes _ _ _)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] with [h] using [subst_clears,subst_term,subst_rationalEq,subst_pairT,subst_natCode]
  refine rationalEq_trans (rationalEq_of_eq (scaled_term _ _ _ _)) ?_
  simpa only [RationalFiniteSum.term,inst2,subst_natCode] using clears_at h hi

theorem average_cancel (X : PTm n) {N : PTm n} (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode N) (multiply (reciprocal (natCode N)) X)) X := by
  have pos := positive_of_le_pos positive_natCode_one (natCode_order _ _ hn)
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode X)
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_reciprocal_right _ (positive_nonzero pos)) (.eqRefl _)).eqTrans
      (multiply_one_left _))

theorem average_le {F w : PTm 2} {D N x y a b : PTm n}
    (hd : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] clears F w D N x y)
    (order : Γ ⊢[PRAAx] le (a*ap2 (sumF w) N y) (D*(N*b))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode a)
      (multiply (reciprocal (natCode N)) (sum F N x))) (natCode b) := by
  apply cancel_scale hn
  apply cancel_scale hd
  have eq := (multiply_interchange (Γ := Γ) (natCode N) (natCode a)
    (multiply (reciprocal (natCode N)) (sum F N x))).eqTrans
    (multiply_rationalEq_congr (rationalEq_refl _) (average_cancel _ hn))
  have lhs := (multiply_congr (.eqRefl (natCode D)) eq).eqTrans
    ((multiply_interchange _ _ _).eqTrans ((multiply_congr (.eqRefl _) (cleared_sum h)).eqTrans
      (natCode_multiply _ _)))
  have rhs := (multiply_congr (Γ := Γ) (.eqRefl (natCode D)) (natCode_multiply N b)).eqTrans
    (natCode_multiply _ _)
  exact rationalLE_congr lhs.eqSymm rhs.eqSymm (natCode_order _ _ order)

#print axioms average_le

end LeanProofs.IPRA.Analysis.RationalClearedSums
