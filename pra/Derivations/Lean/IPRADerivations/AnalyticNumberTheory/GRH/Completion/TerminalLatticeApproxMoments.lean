import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxPowers

/-! Apply the fixed precision criterion to the actual sequence of
rational observations in the determinant descent. -/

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
open SpreadCodedMatrixAlgebra (same_refl matScale_mul matScale_add matScale_one rightMap_scale_right
  rightMap_scale_left rightMap_add_left canonicalCells)
open SpreadCodedPAdicIntegrality (matDivisible_congr_exp matDivisible_matScale matDivisible_matAdd)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk subst_walk)
open TerminalLatticeDescent (horizon subst_guard subst_run subst_limit)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def certificate (p G X L C Z E B r m : PTm n) :=
  matIntegral p C r m ⋏ matIntegral p L m r ⋏ matIntegral p Z r r ⋏
  matIntegral p E r m ⋏ matIntegral p B m m ⋏
  action G X C Z E r m ⋏ recovery p G L C B r m

ipra_subst certificate [subst_matIntegral,subst_action,subst_recovery]

theorem bound (p G X L C Z E B r m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] certificate p G X L C Z E B r m) :
    Γ ⊢[PRAAx] integralMatrix p (product G (walk X (unit m) m j) m) m := by
  unfold certificate at h
  ipra_rcases h as ⟨hc,hl,hz,he,hb,u,t⟩
  have a := powers _ _ _ _ _ _ _ _ _ _ j hp hc hl hz he hb u t
  exact product_int _ _ _ _ (recover _ _ _ _ _ _ _ _ hp hl hb t a)

theorem moments (p G X L C Z E B r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero (determinant G m))
    (h : Γ ⊢[PRAAx] certificate p G X L C Z E B r m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p G X m := by
  refine .andI hn ?_
  unfold horizon
  ipra_enter [_hj,_fit] with [hp,h] using [Fermat.subst_prime,subst_certificate,subst_run,subst_guard,subst_limit]
  ipra_rw [TerminalLatticeDescent.start] using [subst_guard]
  exact bound _ _ _ _ _ _ _ _ _ _ _ hp h

#print axioms bound
#print axioms moments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
