import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryIdentify

/-! Two divisibility tests decide the existence of a primitive candidate. -/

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


def exceptional (q t : PTm n) := dvd (lengthSq q t) (num 4*(q*q)) ⋎
  dvd (lengthSq (q*q) t) (num 4*(q*q))

variable (hq : Γ ⊢[PRAAx] prime q) (hQ : Γ ⊢[PRAAx] le one Q)
  (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
include hq hQ prog

theorem test (h : Γ ⊢[PRAAx] candidate q x y) :
    Γ ⊢[PRAAx] exceptional q (radical q Q) := by
  have c := chart_short hq hQ prog
  have u := prime_pos hq
  have t := h.andE₂.andE₂
  have v := lt_of_lt_of_le (by ipra_le! : Γ ⊢[PRAAx] lt (num 4) (num 9239)) (norm_lower x t.andE₁)
  exact .orE (branches hq v t.andE₂.andE₂)
    (.orI₁ (transfer h.wk (identify hq.wk h.wk (.orI₁ (.eqRefl _)) u.wk c.wk.andE₁ Prf.hyp0)))
    (.orI₂ (transfer h.wk (identify hq.wk h.wk (.orI₂ (.eqRefl _)) (Common.one_le_mul _ _ u.wk u.wk)
      c.wk.andE₂ Prf.hyp0)))

omit hQ prog in
theorem candidate_of_short (c : Γ ⊢[PRAAx] short q m x y)
    (f : Γ ⊢[PRAAx] dvd (norm x y) (num 4*(q*q))) : Γ ⊢[PRAAx] candidate q x y := by
  have z := box (prime_pos hq) c.andE₁ f
  exact .andI z.andE₁ (.andI z.andE₂ (.andI c.andE₁ (.andI c.andE₂.andE₁ f)))

theorem recover_candidate (h : Γ ⊢[PRAAx] exceptional q (radical q Q)) :
    let t := radical q Q
    Γ ⊢[PRAAx] candidate q (abscissa q t) (ordinate q t) ⋎
      candidate q (abscissa (q*q) t) (ordinate (q*q) t) := by
  have c := chart_short hq hQ prog
  exact .orE h (.orI₁ (candidate_of_short hq.wk c.wk.andE₁ Prf.hyp0))
    (.orI₂ (candidate_of_short hq.wk c.wk.andE₂ Prf.hyp0))

#print axioms test
#print axioms candidate_of_short
#print axioms recover_candidate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
