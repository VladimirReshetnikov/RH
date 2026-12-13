import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxCongruence

/-! Use the coded adjugate to supply the left inverse. For the
integer trace Hankel matrix only rank and the two tests remain. -/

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
open TerminalIndexSplit (dilate dilate_entry subst_dilate)
open TerminalTraceRecovery (hankel nonsingular)
open TerminalLatticeDescent (hankel_integral hankel_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dilate_integral (p c U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] integralMatrix p (dilate c U m) m) :
    Γ ⊢[PRAAx] matIntegral p (lift (dilate c U m) m) m m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hu] using [Fermat.subst_prime,subst_dilate,subst_integralMatrix,subst_lift]
  ipra_scope [i,j] sh Δ shifting [p,c,U,m]
  have e := RationalArithmetic.guard_congr (dilate_entry c' U' m' i j hi hj)
    (RationalArithmetic.multiply_guard _ _)
  exact qDivisible_congr _ _ (matrix_lookup _ _ _ _ _ hi hj).eqSymm
    (embedded _ _ hp e (TerminalIndexedLattice.at_cell _ _ _ _ _ hu hi hj))

theorem by_observation (p G X L C Z r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (TerminalLatticeChart.cost G m))
    (hg : Γ ⊢[PRAAx] integralMatrix p G m)
    (h : Γ ⊢[PRAAx] congruences p (loss p G m) G X L C Z r m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p G X m := by
  have b := dual p G m hp hn hg
  ipra_rw [TerminalLatticeChart.cost_eq] at hn using [RationalPrimeValuation.subst_nonzero]
  exact by_congruences _ _ _ _ _ _ _ (lift (back p G m) m) _ _ hp hn
    (dilate_integral _ _ _ _ hp b.andE₁) b.andE₂ h

theorem by_hankel (p T X L C Z r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonsingular T m)
    (h : Γ ⊢[PRAAx] congruences p (loss p (hankel T m) m) (hankel T m) X L C Z r m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (hankel T m) X m :=
  by_observation _ _ _ _ _ _ _ _ hp (hankel_rank _ _ hn) (hankel_integral _ _ _ hp) h

#print axioms dilate_integral
#print axioms by_observation
#print axioms by_hankel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
