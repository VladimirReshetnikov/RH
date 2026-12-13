import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxDecompose

/-! Identify both diagonal observations with coded scalar multiplication.
The recovery congruence uses exactly one more digit than the action. -/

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
open private scalar from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotScalar
open private paired from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxStep

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagonal (p v m : PTm n) :
    Γ ⊢[PRAAx] same (lift (clearing p v m) m) (matScale (factor p v) (matId m) m m) m m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_lift,subst_clearing,subst_factor,subst_matScale,subst_matId]
  ipra_scope [i,j] sh Δ shifting [p,v,m]
  refine (TerminalIndexedMatrix.get (scalar (ratio p' v' zero) m') hi hj).eqTrans ?_
  refine (TerminalIndexedScale.entry (factor p' v') _ _ _ hi hj).eqTrans ?_
  exact (qmul_commutative _ _).eqTrans ((matScale_at _ _ _ _ _ _ hi hj).eqTrans
    (qmul_congr (.eqRefl _) (matId_at _ _ _ hi hj))).eqSymm

theorem applied (p v E r m : PTm n) (he : Γ ⊢[PRAAx] canonicalCells E r m) :
    Γ ⊢[PRAAx] same (rightMap E (lift (clearing p v m) m) r m m) (matScale (factor p v) E r m) r m :=
  chain (pre E r (diagonal _ _ _)) (chain (rightMap_scale_right _ _ _ _ _ _)
    (matScale_congr (.eqRefl _) (rightMap_id_right _ _ _ he)))

theorem extra (p v m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] same (weighed p one (clearing p v m) m) (lift (clearing p (succ v) m) m) m m := by
  have a := matScale_congr (Prf.eqRefl (factor p one)) (diagonal (Γ := Γ) p v m)
  have e := (qmul_commutative _ _).eqTrans (paired p v hp)
  exact chain (chain a (matScale_mul _ _ _ _ _))
    (chain (matScale_congr e (same_refl _ _ _)) (flip (diagonal _ _ _)))

#print axioms diagonal
#print axioms applied
#print axioms extra

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
