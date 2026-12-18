import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianWeightedGrid

/-! Bound a linear combination of Weyl columns by the square of
the sum of its actual coefficient sizes. Empty support and zero
coefficients are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedWeyl

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalFubini (columnSumBody column_sum_at)
open GaussianRationalL1 (qL1 qL1_nonnegative square_monotone)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalConvexSecants (scale)
open RationalGaussianRealPart (realBody real_sum)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalRowGramHadamardSchedule (columnCaps column_caps_at)
open TerminalWeightedGrid (grid total weighted column_cost)
open TerminalWeightedRow (mass massBody mass_at row_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

theorem total_bound (A C b X R : PTm n) (h : Γ ⊢[PRAAx] columnCaps w A b X zero R) :
    Γ ⊢[PRAAx] rationalLE (total A C b X) (multiply (mass C X) R) := by
  let T := realBody (columnSumBody grid)
  have l := real_sum (Γ := Γ) (columnSumBody grid) X (pairT b (pairT A C))
  have r := (sum_homogeneous (Γ := Γ) massBody X R C).eqTrans (multiply_commutative _ _)
  refine rationalLE_congr l.eqSymm r ?_
  refine RationalFiniteSum.sum_monotone T (scaledBody massBody) X (pairT b (pairT A C)) (pairT R C) ?_
  ipra_enter [hj] with [h]
  ipra_scope j sh Δ shifting [A,C,b,X,R]
  let P := qL1 (cell C' j zero)
  have left : Δ ⊢[PRAAx] RationalFiniteSum.term T j (pairT b' (pairT A' C')) ≐
      multiply P (diagonalValue w A' b' zero j) := by
    simpa only [T,realBody,RationalFiniteSum.term,inst2,subst_fstT] using
      (congrFst (column_sum_at (Γ := Δ) grid j b' (pairT A' C'))).eqTrans (column_cost A' C' j b')
  have right := (scaled_term (Γ := Δ) massBody j R' C').eqTrans
    ((multiply_congr (.eqRefl _) (mass_at C' j)).eqTrans (multiply_commutative _ _))
  exact rationalLE_congr left.eqSymm right.eqSymm
    (multiply_monotone P _ _ (qL1_nonnegative _) (column_caps_at w A' b' X' zero R' j h hj))

theorem actual (A C b X R : PTm n) (h : Γ ⊢[PRAAx] columnCaps w A b X zero R) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w (rightMap A C b X one) b zero zero)
      (multiply (multiply (mass C X) (mass C X)) R) := by
  have pos := (row_bound (Γ := Γ) A C zero X).andE₁
  exact transitive (weighted A C b X) (rationalLE_congr (.eqRefl _)
    (multiply_associative _ _ _).eqSymm (multiply_monotone _ _ _ pos (total_bound A C b X R h)))

theorem bounded (A C b X W R : PTm n)
    (hR : Γ ⊢[PRAAx] sign R)
    (hw : Γ ⊢[PRAAx] rationalLE (mass C X) (natCode W))
    (h : Γ ⊢[PRAAx] columnCaps w A b X zero R) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w (rightMap A C b X one) b zero zero) (scale (W*W) R) := by
  have pos := (row_bound (Γ := Γ) A C zero X).andE₁
  have a := square_monotone _ _ pos hw
  exact transitive (actual A C b X R h) (rationalLE_congr (.eqRefl _)
    (multiply_congr (natCode_multiply W W) (.eqRefl _)) (multiply_monotone_right _ _ R hR a))

#print axioms actual
#print axioms bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedWeyl

namespace LeanProofs.IPRA.Analysis.GaussianWeightedWeyl

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedWeyl
  (total_bound actual bounded)

end LeanProofs.IPRA.Analysis.GaussianWeightedWeyl
