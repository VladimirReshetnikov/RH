import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovColumn

/-! Congruence calculus for the two sides of a rectangular product. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open SpreadCodedMatrixAlgebra (matSub_congr same_refl rightMap_sub_left rightMap_sub_right)
open SpreadCodedPAdicIntegrality (matDivisible_of_same matDivisible_congr_exp matDivisible_rightMap)
open TerminalLatticeApprox (via_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def near (p k A B r s : PTm n) := matDivisible p k (matSub A B r s) r s
ipra_subst near [subst_matDivisible,subst_matSub]

variable {p k A B C D r s m : PTm n}

theorem transport (a : Γ ⊢[PRAAx] same A C r s) (b : Γ ⊢[PRAAx] same B D r s)
    (h : Γ ⊢[PRAAx] near p k C D r s) : Γ ⊢[PRAAx] near p k A B r s :=
  matDivisible_of_same (matSub_congr a b) h

theorem trans (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] near p k A B r s) (b : Γ ⊢[PRAAx] near p k B C r s) :
    Γ ⊢[PRAAx] near p k A C r s :=
  via_table hp a b

theorem left (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matIntegral p A r s) (b : Γ ⊢[PRAAx] near p k B C s m) :
    Γ ⊢[PRAAx] near p k (rightMap A B r s m) (rightMap A C r s m) r m :=
  matDivisible_of_same (flip (rightMap_sub_right _ _ _ _ _ _))
    (matDivisible_congr_exp (zero_add k) (matDivisible_rightMap hp a b))

theorem right (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] near p k A B r s) (b : Γ ⊢[PRAAx] matIntegral p C s m) :
    Γ ⊢[PRAAx] near p k (rightMap A C r s m) (rightMap B C r s m) r m :=
  matDivisible_of_same (flip (rightMap_sub_left _ _ _ _ _ _))
    (matDivisible_congr_exp (add_zero k) (matDivisible_rightMap hp a b))

theorem near_at {i j : PTm n} (h : Γ ⊢[PRAAx] near p k A B r s)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] qDivisible p k (qsub (cell A i j) (cell B i j)) :=
  qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ hi hj) (matDivisible_at h hi hj)

#print axioms transport
#print axioms trans
#print axioms left
#print axioms right
#print axioms near_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
