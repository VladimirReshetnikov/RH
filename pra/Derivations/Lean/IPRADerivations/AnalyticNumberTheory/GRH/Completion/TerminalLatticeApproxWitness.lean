import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxObservation

/-! The auxiliary dimension and matrices may depend on the prime by
an object-level existential. None enters the deterministic pivot clock. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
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
open TerminalLatticeDescent (subst_horizon subst_limit)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalPrimeValuation (subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst congruences [subst_matIntegral,subst_matDivisible,subst_lift,subst_rightMap,subst_matSub]

def witness (p v G X m : PTm n) : Fm PTm n :=
  let t : PTm (n+1) := var 0
  Fm.ex (congruences (Syn.shift p) (Syn.shift v) (Syn.shift G) (Syn.shift X)
    (fstT (fstT t)) (sndT (fstT t)) (fstT (sndT t)) (sndT (sndT t)) (Syn.shift m))

theorem supply (p v G X L C Z r m : PTm n)
    (hc : Γ ⊢[PRAAx] congruences p v G X L C Z r m) :
    Γ ⊢[PRAAx] witness p v G X m := by
  refine .exI (pairT (pairT L C) (pairT Z r)) ?_
  simp only [subst_congruences,Syn.subst_inst_shift,subst_fstT,subst_sndT,Syn.subst_var,Syn.inst_zero]
  ipra_transport hc using [subst_congruences] <;> ipra_pair_simp

abbrev observedPowers (p G X m : PTm n) := TerminalIndexSplit.moments p G X m
ipra_subst observedPowers [TerminalIndexSplit.moments,subst_nonzero,subst_determinant,subst_horizon,subst_limit]

theorem witness_hankel (p T X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular T m)
    (h : Γ ⊢[PRAAx] witness p (loss p (TerminalTraceRecovery.hankel T m) m)
      (TerminalTraceRecovery.hankel T m) X m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (TerminalTraceRecovery.hankel T m) X m := by
  change Γ ⊢[PRAAx] observedPowers _ _ _ _
  ipra_obtain hw := h with [hp,hn] using [Fermat.subst_prime,TerminalTraceRecovery.subst_nonsingular,
    TerminalTraceRecovery.subst_hankel,subst_observedPowers,TerminalLatticeDescent.subst_loss]
  exact by_hankel _ _ _ _ _ _ _ _ hp hn hw

theorem witness_scalar (p v X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] witness p v (clearing p v m) X m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.moments p (clearing p v m) X m := by
  change Γ ⊢[PRAAx] observedPowers _ _ _ _
  ipra_obtain hw := h with [hp] using [Fermat.subst_prime,subst_observedPowers,subst_clearing]
  exact by_scalar _ _ _ _ _ _ _ _ hp hw

#print axioms supply
#print axioms witness_hankel
#print axioms witness_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
