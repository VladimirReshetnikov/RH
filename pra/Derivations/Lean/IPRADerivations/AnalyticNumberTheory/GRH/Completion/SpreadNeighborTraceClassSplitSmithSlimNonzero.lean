import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimSecond
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimUndo
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimBackward

/-! Each selected Smith direction of a genuine base isometry has a
nonintegral imaginary column, independently of the prime size. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open Denominator (imag)
open SpreadNeighborSplitWeak (modulus)

theorem first_of_integral (s e p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] maps s e p zero q k X) (hj : Γ ⊢[PRAAx] lt j (halfRank s e))
    (b : Γ ⊢[PRAAx] column (rightMap (imag s e p zero q k X one) (basis s e)
      (halfRank s e) (halfRank s e) (halfRank s e)) (halfRank s e) j) :
    Γ ⊢[PRAAx] column (paired s e p q k X) (width s e) j := by
  have a := between_first s e p zero hq hk h.andE₂.andE₁
  have d := between_second s e p zero hq hk h.andE₂.andE₂
  have r := cleared_real s e one (rightMap_canonical _ _ _ _ _) a d
  exact aligned_column (shear q (modulus s e)) (invRoot q (modulus s e)) r hj b
    (second_column s e p hq hk h hj)

theorem back_to_target (s e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] isometry s e p zero q k X Y)
    (hj : Γ ⊢[PRAAx] lt j (halfRank s e))
    (b : Γ ⊢[PRAAx] column (paired s e p q k X) (width s e) j) :
    let N := width s e
    Γ ⊢[PRAAx] column (rightMap (inbound s e q k) (bothInput s e q) N N N) N j :=
  backwards (inverse_transition s e hp (zero_le _)).andE₂ h.andE₂.andE₂.andE₂
    (rightMap_canonical _ _ _ _ _) (zero_bases s e p).andE₂ h.andE₂.andE₁.andE₁ (first_lt s e hj) b

theorem nonintegral (s e : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] isometry s e p zero q k X Y) (hj : Γ ⊢[PRAAx] lt j k) :
    let W := halfRank s e
    Γ ⊢[PRAAx] neg (column (rightMap (imag s e p zero q k X one) (basis s e) W W W) W j) := by
  have t := lt_of_lt_of_le hj hk
  exact .impI ((forbidden s e hq hk hj).wk.impE (back_to_target s e hp.wk h.wk t.wk
    (first_of_integral s e p (prime_pos hq.wk) hk.wk h.andE₁.wk t.wk Prf.hyp0)))

#print axioms first_of_integral
#print axioms back_to_target
#print axioms nonintegral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
