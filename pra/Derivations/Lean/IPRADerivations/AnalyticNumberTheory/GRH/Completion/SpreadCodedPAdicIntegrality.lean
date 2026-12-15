import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedMatrixAlgebra
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPrimeDivisibility

/-! # Prime-power divisibility for the spread matrix operations

The general scalar, Gaussian and rectangular matrix theorems are
re-exported here for users of the spread matrix API. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedPAdicIntegrality

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read subst_same subst_row)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matId matAdd_at matSub_at matScale_at matId_at
   subst_matAdd subst_matSub subst_matScale subst_matId)

export RationalPrimeDivisibility (
  sDivisible subst_sDivisible sDivisible_QF sDivisible_congr_all sDivisible_congr
  sDivisible_congr_exp sDivisible_mono sDivisible_zero_exp sDivisible_of_represents
  sDivisible_normalize sDivisible_add sDivisible_negative sDivisible_multiply qDivisible
  qIntegral subst_qDivisible subst_qIntegral qDivisible_QF qIntegral_QF qDivisible_congr
  qIntegral_congr qDivisible_congr_exp qDivisible_congr_prime qDivisible_mono
  qDivisible_of_represents qDivisible_qzero qIntegral_qone qDivisible_qadd
  qDivisible_qnegative qDivisible_qsub qDivisible_qmul qDivisible_point qDivisible_recode
  qIntegral_point qIntegral_recode qDivisible_power qDivisibleTerms subst_qDivisibleTerms
  qDivisible_term qDivisible_sum
  matDivisibleRow matDivisible matIntegral subst_matDivisibleRow subst_matDivisible
  subst_matIntegral matDivisibleSyntax matDivisibleBit subst_matDivisibleBit
  matDivisible_of_bit bit_of_matDivisible matDivisible_at matDivisible_congr_exp
  matDivisible_congr_prime matDivisible_mono matIntegral_of_divisible matDivisible_rightMap
  matIntegral_rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matDivisible_of_same {p k A B M N : PTm n}
    (hs : Γ ⊢[PRAAx] same A B M N) (h : Γ ⊢[PRAAx] matDivisible p k B M N) :
    Γ ⊢[PRAAx] matDivisible p k A M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hs, h] using [subst_same, subst_matDivisible]
  exact qDivisible_congr _ _ (read hs hi hj).eqSymm (matDivisible_at h hi hj)

theorem matDivisible_matAdd {p k A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k A M N) (hb : Γ ⊢[PRAAx] matDivisible p k B M N) :
    Γ ⊢[PRAAx] matDivisible p k (matAdd A B M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha, hb] using [subst_prime, subst_matDivisible, subst_matAdd]
  exact qDivisible_congr _ _ (matAdd_at _ _ _ _ _ _ hi hj).eqSymm
    (qDivisible_qadd hp (matDivisible_at ha hi hj) (matDivisible_at hb hi hj))

theorem matDivisible_matSub {p k A B M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k A M N) (hb : Γ ⊢[PRAAx] matDivisible p k B M N) :
    Γ ⊢[PRAAx] matDivisible p k (matSub A B M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha, hb] using [subst_prime, subst_matDivisible, subst_matSub]
  exact qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ hi hj).eqSymm
    (qDivisible_qsub hp (matDivisible_at ha hi hj) (matDivisible_at hb hi hj))

theorem matDivisible_matScale {p j k c A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] qDivisible p j c) (ha : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisible p (j + k) (matScale c A M N) M N := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, hc, ha]
    using [subst_prime, subst_qDivisible, subst_matDivisible, subst_matScale]
  exact qDivisible_congr _ _ (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (qDivisible_qmul hp hc (matDivisible_at ha hi hj))

theorem matIntegral_matId (p N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matIntegral p (matId N) N N := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp] using [subst_prime, subst_matId]
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have e := (matId_at (Syn.shift (Syn.shift N)) (var 1) (var 0) hi.wk hj.wk).eqTrans
      (delta_equal _ _ Prf.hyp0)
    exact qDivisible_congr _ zero e.eqSymm (qIntegral_qone _ hp.wk)
  · have e := (matId_at (Syn.shift (Syn.shift N)) (var 1) (var 0) hi.wk hj.wk).eqTrans
      (delta_unequal _ _ Prf.hyp0)
    exact qDivisible_congr _ zero e.eqSymm (qDivisible_qzero _ zero hp.wk)

theorem matDivisible_adjoint {p k A M N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matDivisible p k A M N) :
    Γ ⊢[PRAAx] matDivisible p k (adjoint A M N) N M := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi, hj] with [hp, ha] using [subst_prime, subst_matDivisible, subst_adjoint]
  exact qDivisible_congr _ _ (adjoint_at _ _ _ _ _ hj hi).eqSymm
    (qDivisible_point hp (matDivisible_at ha hj hi))

theorem matDivisible_pull {p k G' F N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hG' : Γ ⊢[PRAAx] matIntegral p G' N N) (hF : Γ ⊢[PRAAx] matDivisible p k F N N) :
    Γ ⊢[PRAAx] matDivisible p (k + k) (pull G' F N) N N := by
  have h1 := matDivisible_congr_exp (zero_add k) (matDivisible_rightMap hp hG' hF)
  exact matDivisible_rightMap hp (matDivisible_adjoint hp hF) h1

theorem matIntegral_pull {p G' F N : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hG' : Γ ⊢[PRAAx] matIntegral p G' N N) (hF : Γ ⊢[PRAAx] matIntegral p F N N) :
    Γ ⊢[PRAAx] matIntegral p (pull G' F N) N N :=
  matDivisible_congr_exp (add_zero zero) (matDivisible_pull hp hG' hF)

#print axioms matDivisible_of_same
#print axioms matDivisible_matAdd
#print axioms matDivisible_matSub
#print axioms matDivisible_matScale
#print axioms matIntegral_matId
#print axioms matDivisible_adjoint
#print axioms matDivisible_pull
#print axioms matIntegral_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedPAdicIntegrality
