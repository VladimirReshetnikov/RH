import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxContraction

/-! Recover G W from C W even if the recovery G = L C
is only accurate up to an integral multiple of p G. The auxiliary
matrices may have Gaussian rational entries. -/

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
open SpreadCodedPAdicIntegrality (matDivisible matDivisibleRow qIntegral_qone qDivisible_qzero)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def recovery (p G L C B r m : PTm n) :=
  same (lift G m) (matAdd (rightMap L C m r m)
    (rightMap B (weighed p one G m) m m m) m m) m m

def observed (p C W r m : PTm n) := matIntegral p (rightMap C (lift W m) r m m) r m

ipra_subst recovery [subst_same,subst_lift,subst_matAdd,subst_rightMap,subst_weighed]
ipra_subst observed [subst_matIntegral,subst_rightMap,subst_lift]

theorem unit_observed (p C r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] matIntegral p C r m) :
    Γ ⊢[PRAAx] observed p C (unit m) r m := by
  have h : Γ ⊢[PRAAx] matIntegral p (lift (unit m) m) m m := by
    unfold matIntegral matDivisible matDivisibleRow
    ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime,subst_lift,subst_unit]
    ipra_scope [i,j] sh Δ shifting [p,m]
    have u := TerminalIndexedCompanion.unit_lookup m' i j hi hj
    refine qDivisible_congr _ _ ((matrix_lookup (unit m') _ _ _ _ hi hj).eqTrans (embed_congr u)).eqSymm ?_
    ipra_by_cases e : i ≐ j with *
    · exact qDivisible_congr _ _ ((embed_congr (RationalArithmetic.select_one _ _ _ (eqb_of_eq e))).eqTrans
        RationalGaussianEmbedding.embed_one).eqSymm (qIntegral_qone _ hp)
    · exact qDivisible_congr _ _ ((embed_congr (RationalArithmetic.select_zero _ _ _ (eqb_of_ne e))).eqTrans
        RationalGaussianEmbedding.embed_zero).eqSymm (qDivisible_qzero _ _ hp)
  exact matIntegral_rightMap hp hc h

theorem recover (p G L C B W r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] matIntegral p L m r) (hb : Γ ⊢[PRAAx] matIntegral p B m m)
    (h : Γ ⊢[PRAAx] recovery p G L C B r m) (a : Γ ⊢[PRAAx] observed p C W r m) :
    Γ ⊢[PRAAx] matIntegral p (lift (product G W m) m) m m := by
  have f : Γ ⊢[PRAAx] same (lift (product G W m) m) (rightMap (lift G m) (lift W m) m m m) m m :=
    lift_product _ _ _
  have x := chain (chain f (post (lift W m) m h)) (rightMap_add_left _ _ _ _ _ _)
  have y := chain (rightMap_scale_left (Γ := Γ) (factor p one) (lift G m) (lift W m) m m m)
    (matScale_congr (.eqRefl _) (flip f))
  have z := chain (assoc B (weighed p one G m) (lift W m) m m m m) (pre B m y)
  have s := chain x (matAdd_congr (assoc L C (lift W m) m r m m) z)
  exact contraction p _ B _ m hp (matIntegral_rightMap hp hl a) hb s

#print axioms unit_observed
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
