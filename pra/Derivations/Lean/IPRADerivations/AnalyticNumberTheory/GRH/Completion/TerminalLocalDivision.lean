import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalFees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedValuation

/-! Left multiplication by the signed local diagonal divides
each rational entry by the prime power for its own row. The
result is integral when each nonzero entry has the prescribed
valuation, including when the exponent is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDivision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at product_lookup)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal_dot weight_upper)
open Primes (prime)
open RationalArithmetic (select_zero select_one multiply multiply_guard guard_congr)
open RationalDeterminantPrimeIntegral (integral)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_zero embed_multiply)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPrimeValuation (nonzero value value_multiply value_ratio)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open TerminalLocalDirections (factor diagonal lookup subst_factor subst_diagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same (D : ZB) (p m y i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (matrix (diagonal D p m y) m m) i k ≐
      cell (GaussianScalarDiagonalDeterminant.diagonal (embed (factor D p i y)) m m) i k := by
  refine (lookup _ _ _ _ _ _ hi hk).eqTrans
    (Prf.eqTrans ?_ (TerminalIndexedScale.entry _ _ _ _ hi hk).eqSymm)
  ipra_by_cases e : i ≐ k with *
  · exact (embed_congr (select_one _ _ _ (eqb_of_eq e))).eqTrans
      ((qmul_congr (delta_equal _ _ e) (.eqRefl _)).eqTrans
        ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _)))).eqSymm
  · exact ((embed_congr (select_zero _ _ _ (eqb_of_ne e))).eqTrans embed_zero).eqTrans
      ((qmul_congr (delta_unequal _ _ e) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

private theorem dot (D : ZB) (p m y Y i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot (matrix (diagonal D p m y) m m) Y m i j ≐
      scalarDot (GaussianScalarDiagonalDeterminant.diagonal (embed (factor D p i y)) m m) Y m i j := by
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi] using [subst_matrix,subst_diagonal,subst_factor]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (same D _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem entry (D : ZB) (p m y Y i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (product (diagonal D p m y) Y m) i j ≐
      multiply (factor D p i y) (cell Y i j) := by
  have guard := guard_congr (product_cell (diagonal D p m y) Y m i j hi hj)
    (RationalFiniteSum.sum_well_formed _ _ _)
  apply canonical_equal_of_embedding _ _ guard (multiply_guard _ _)
  refine (product_cell_embedding _ _ _ _ _ hi hj).eqTrans ((product_lookup _ _ _ _ _ hi hj).eqTrans ?_)
  refine (dot D p m y (matrix Y m m) i j hi).eqTrans ((diagonal_dot _ _ _ _ _ _ hi).eqTrans ?_)
  exact (qmul_congr (weight_upper _ _ _ hi) (matrix_lookup _ _ _ _ _ hi hj)).eqTrans
    (embed_multiply _ _).eqSymm

theorem integral_at (D : ZB) (p m y Y i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] nonzero (cell Y i j) ⟶ zle (D.val i y) (value p (cell Y i j))) :
    Γ ⊢[PRAAx] integral p (cell (product (diagonal D p m y) Y m) i j) := by
  refine TerminalLocalCoefficient.transfer _ (entry _ _ _ _ _ _ _ hi hj) ?_
  apply TerminalIndexedValuation.integral_of_nonnegative _ _ hp (multiply_guard _ _)
  ipra_enter [hn] with [hp,h]
  have right := (TerminalIndexedFactors.factors _ _ hn).andE₂
  have rate := value_ratio p (inst2 D.neg i y) (inst2 D.pos i y) hp
  have prod := value_multiply p (factor D p i y) (cell Y i j) hp rate.andE₁ right
  have e : (nonzero (multiply (factor D p i y) (cell Y i j)) :: Γ) ⊢[PRAAx]
      ZT.eq (value p (multiply (factor D p i y) (cell Y i j)))
      (-(D.val i y)+value p (cell Y i j)) := by
    apply ZT.derive
    rw [ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_add]
    exact congrArg (· + _) (ZT.toZ_eq rate.andE₂)
  ipra_zle zsl (h.impE right) with ZT.toZ_eq e

#print axioms integral_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalDivision
