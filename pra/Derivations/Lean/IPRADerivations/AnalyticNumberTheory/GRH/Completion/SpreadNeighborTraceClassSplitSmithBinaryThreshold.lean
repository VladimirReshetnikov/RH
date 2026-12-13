import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryLarge

/-! A small conic height forces the exceptional prime 1 + 9239j² and saturates the lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}


theorem strong_product (a : Γ ⊢[PRAAx] le (num 9238) i)
    (b : Γ ⊢[PRAAx] le (num 4) (j*j)) (h : Γ ⊢[PRAAx] norm i j ≐ q) :
    Γ ⊢[PRAAx] le q (i*i*(j*j)) := by
  have v := le_trans (mul_le_mul_right _ a) (mul_le_mul_left _ a)
  have t : Γ ⊢[PRAAx] le (num 18478) (i*i) := by ipra_le! with [v]
  have z := mul_le_mul_right (j*j) t
  have w := mul_le_mul_left (i*i) b
  unfold norm at h
  refine Common.mul_cancel_le (show Γ ⊢[PRAAx] le one two by ipra_le!) ?_
  ipra_le sl z + sl w + 2 * 𝔞 i * 𝔞 i with 2 * natEq h

def extreme (q i j y : PTm n) :=
  le (num 16*q) y ⋎ (i ≐ one ⋏ q ≐ one + num 9239*(j*j) ⋏ num 9239*y + num 16 ≐ num 16*q)

theorem threshold (hq : Γ ⊢[PRAAx] prime q) (hQ : Γ ⊢[PRAAx] le one Q)
    (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
    (c : Γ ⊢[PRAAx] short q q i j) (v : Γ ⊢[PRAAx] norm i j ≐ q ⋏ heights q i j y) :
    Γ ⊢[PRAAx] extreme q i j y := by
  have h := v.andE₁
  have b := second_large c.andE₁ (second_even hQ prog h)
  have f := first_large hQ prog (nonzero_first hq c) h
  ipra_cases v.andE₂ as [r,s] with [h,b,f]
  · have z := mul_le_mul_left (num 4*q) b
    exact .orI₁ (by ipra_le! with [z,r])
  ipra_cases f as [t,w] with [h,b,s]
  · have u := congrMul t t
    have g := h.eqSymm.eqTrans (congrAdd (u.eqTrans (one_mul _)) (.eqRefl _))
    have z := s.eqTrans (congrMul (congrMul (.eqRefl _) u) (.eqRefl _))
    exact .orI₂ (.andI t (.andI g (by ipra_lc 9239 * natEq z - 16 * natEq g)))
  · have z := strong_product w b h
    exact .orI₁ (by ipra_le! with [z,s])

#print axioms strong_product
#print axioms threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
