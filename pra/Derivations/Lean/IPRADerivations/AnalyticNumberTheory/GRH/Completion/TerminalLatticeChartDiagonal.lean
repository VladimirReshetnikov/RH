import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalDivision

/-! The rational local diagonal comes from the first column of the
sampled action. Its denominator test needs only those scalar values. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal_dot weight_upper)
open Primes (prime)
open RationalArithmetic (select_one select_zero)
open RationalDeterminantPrimeIntegral (integral subst_integral integralMatrix integralRow)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_zero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (lift subst_lift mul)
open TerminalLocalCoefficient (transfer integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def diagBody : PTm 3 := TerminalLocalDiagonal.entry (cell (var 2) (var 0) zero) (var 0) (var 1)
def diag (A m : PTm n) := table diagBody m m A
def firstIntegral (p A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p) (cell (Syn.shift A) (var 0) zero))

ipra_subst diag
ipra_subst firstIntegral [subst_integral,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem diag_at (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diag A m) i j ≐ TerminalLocalDiagonal.entry (cell A i zero) i j := by
  refine (table_lookup diagBody m m _ i j hi hj).eqTrans ?_
  ipra_eval [diagBody]

theorem diag_integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] firstIntegral p A m) : Γ ⊢[PRAAx] integralMatrix p (diag A m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,h] using [Fermat.subst_prime,subst_firstIntegral,subst_diag]
  ipra_scope [i,j] sh Δ shifting [A,m]
  ipra_specialize h at i as w with [hi] using [firstIntegral,subst_integral,subst_cell]
  refine transfer _ (diag_at A' m' i j hi hj) ?_
  ipra_by_cases e : i ≐ j with *
  · exact transfer _ (select_one _ _ _ (eqb_of_eq e)) w
  · exact transfer _ (select_zero _ _ _ (eqb_of_ne e)) (integer _ _ hp)

private theorem compare (A m i k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (lift (diag A m) m) i k ≐
      cell (GaussianScalarDiagonalDeterminant.diagonal (embed (cell A i zero)) m m) i k := by
  refine (matrix_lookup _ _ _ _ _ hi hk).eqTrans ((embed_congr (diag_at _ _ _ _ hi hk)).eqTrans
    (Prf.eqTrans ?_ (TerminalIndexedScale.entry _ _ _ _ hi hk).eqSymm))
  ipra_by_cases e : i ≐ k with *
  · exact (embed_congr (select_one _ _ _ (eqb_of_eq e))).eqTrans
      ((qmul_congr (delta_equal _ _ e) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _)))).eqSymm
  · exact ((embed_congr (select_zero _ _ _ (eqb_of_ne e))).eqTrans embed_zero).eqTrans
      ((qmul_congr (delta_unequal _ _ e) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

theorem diag_action (A Y m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (lift (diag A m) m) Y m) i j ≐ qmul (embed (cell A i zero)) (cell Y i j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ ((right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
      (TerminalIndexedScale.left _ _ _ _ _ hi hj)))
  unfold scalarDot
  ipra_qsum_congr [hk] with [hi] using [subst_lift,subst_diag]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (compare _ _ _ _ hi hk) (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms diag_integral
#print axioms diag_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
