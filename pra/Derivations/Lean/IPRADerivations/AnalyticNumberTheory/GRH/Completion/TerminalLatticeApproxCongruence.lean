import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxCorrection

/-! Two fixed precision tests suffice for the determinant descent.
C and L may be rectangular. Z acts on the larger or smaller space
of observations, independently of the length of the power orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply subst_embed)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open SpreadCodedMatrixAlgebra (matScale matScale_at matAdd matAdd_congr matScale_congr
  subst_matScale subst_matAdd)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible_of_same matIntegral_rightMap
  matDivisible_at subst_matIntegral qIntegral qDivisible_congr)
open SpreadMatrixTrace (same flip chain pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift lift_product)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (canonical_congr canonical_pair)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadCodedMatrixAlgebra (canonicalCells canonicalRow canonical_at subst_canonicalCells
  matSub matSub_at subst_matSub matSub_canonical matAdd_at same_refl rightMap_canonical)
open SpreadMatrixTrace (row subst_row)
open SpreadCodedPAdicIntegrality (matDivisible matDivisibleRow subst_matDivisible)
open TerminalLatticeDescent (clearing subst_clearing)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at rightMap_id_right rightMap_scale_right matScale_mul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalLatticeDescent (loss back dual)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def congruences (p v G X L C Z r m : PTm n) :=
  matIntegral p C r m ⋏ matIntegral p L m r ⋏ matIntegral p Z r r ⋏
  matDivisible p v (matSub (rightMap C (lift X m) r m m) (rightMap Z C r r m) r m) r m ⋏
  matDivisible p (succ v) (matSub (lift G m) (rightMap L C m r m) m m) m m

theorem by_congruences (p v G X L C Z H r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant G m))
    (hh : Γ ⊢[PRAAx] matIntegral p H m m)
    (hy : Γ ⊢[PRAAx] same (rightMap H (lift G m) m m m) (lift (clearing p v m) m) m m)
    (h : Γ ⊢[PRAAx] congruences p v G X L C Z r m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p G X m := by
  unfold congruences at h
  ipra_rcases h as ⟨hc,hl,hz,ha,hb⟩
  have ei := correction_integral _ _ _ _ _ _ _ hp hh ha
  have bi := correction_integral _ _ _ _ _ _ _ hp hh hb
  refine moments p G X L C Z _ _ r m hp hn (.andI hc (.andI hl (.andI hz (.andI ei (.andI bi ?_)))))
  exact .andI (corrected _ _ _ _ _ _ _ _ hp (rightMap_canonical _ _ _ _ _) hy)
    (corrected _ _ _ _ _ _ _ _ hp (lift_canonical _ _) (extra_left _ _ _ _ _ hp hy))

theorem by_scalar (p v X L C Z r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] congruences p v (clearing p v m) X L C Z r m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (clearing p v m) X m :=
  by_congruences _ _ _ _ _ _ _ _ _ _ hp (TerminalLocalDiagonal.valuation p m v zero hp).andE₁
    (SpreadCodedPAdicIntegrality.matIntegral_matId _ _ hp)
    (SpreadCodedMatrixAlgebra.rightMap_id_left _ _ _ (lift_canonical _ _)) h

#print axioms by_congruences
#print axioms by_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
