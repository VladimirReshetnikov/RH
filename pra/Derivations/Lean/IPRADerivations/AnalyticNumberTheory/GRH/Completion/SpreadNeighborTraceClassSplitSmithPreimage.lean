import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDifference

/-! A first-digit inverse modulo p cancels a left factor even when
the right factor has a p² denominator. Clear and then remove a
single power of p on each of two passes. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalHorner (canonical qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr)
variable {p r : PTm n}
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open SpreadCodedLatticeGeometry (qDivisible_mul_inv_prime qDivisible_naturalPoint_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
variable {T : PTm n}

private theorem strip_scalar {x : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonical x)
    (t : Γ ⊢[PRAAx] qDivisible p one (GaussianRationalHorner.qmul (naturalPoint p) x)) :
    Γ ⊢[PRAAx] qIntegral p x := by
  let y := ofGaussian oneCode p
  have e := (qmul_associative (Γ := Γ) y (naturalPoint p) x).eqSymm.eqTrans
    ((qmul_commutative _ _).eqTrans
      ((qmul_congr (.eqRefl x) ((qmul_commutative _ _).eqTrans
        (qmul_naturalPoint_ofGaussian_oneCode (le_trans (le_succ_self one) hp.andE₁)))).eqTrans
        (qmul_one_right x hc)))
  exact qIntegral_congr _ e (qDivisible_mul_inv_prime hp t)

theorem strip_scale (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] canonicalCells T N N)
    (h : Γ ⊢[PRAAx] matDivisible p one (matScale (naturalPoint p) T N N) N N) :
    Γ ⊢[PRAAx] matIntegral p T N N := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hc,h]
    using [subst_prime,subst_canonicalCells,subst_matDivisible,subst_matScale,subst_naturalPoint]
  exact strip_scalar hp (canonical_at hc hi hj) (qDivisible_congr _ _
    (matScale_at _ _ _ _ _ _ hi hj) (matDivisible_at h hi hj))

theorem cancel_residue (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matIntegral p A N N)
    (b : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (d : Γ ⊢[PRAAx] matDivisible p one (matSub H G N N) N N)
    (hc : Γ ⊢[PRAAx] canonicalCells T N N)
    (h : Γ ⊢[PRAAx] matDivisible p one (rightMap H T N N N) N N)
    (t : Γ ⊢[PRAAx] matIntegral p T N N) :
    Γ ⊢[PRAAx] matDivisible p one T N N := by
  have v := matDivisible_of_same (flip (rightMap_sub_left _ _ _ _ _ _))
    (matDivisible_congr_exp (add_zero one) (matDivisible_rightMap hp d t))
  have u := divisible_tail hp (rightMap_canonical _ _ _ _ _) h v
  have e := chain (flip (assoc A G T N N N N)) (chain (post T N b) (rightMap_id_left _ _ _ hc))
  exact matDivisible_of_same (flip e) (matDivisible_congr_exp (zero_add one)
    (matDivisible_rightMap hp a u))

theorem multiply_residue (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matDivisible p one (rightMap H T N N N) N N) :
    Γ ⊢[PRAAx] matDivisible p one (rightMap H (matScale (naturalPoint p) T N N) N N N) N N :=
  matDivisible_of_same (rightMap_scale_right _ _ _ _ _ _)
    (matDivisible_congr_exp (add_zero one)
      (matDivisible_matScale hp (qDivisible_naturalPoint_prime hp) (matIntegral_of_divisible hp h)))

theorem cancel_poles (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] matIntegral p A N N)
    (b : Γ ⊢[PRAAx] same (rightMap A G N N N) (matId N) N N)
    (d : Γ ⊢[PRAAx] matDivisible p one (matSub H G N N) N N)
    (hc : Γ ⊢[PRAAx] canonicalCells T N N)
    (h : Γ ⊢[PRAAx] matDivisible p one (rightMap H T N N N) N N)
    (t : Γ ⊢[PRAAx] matIntegral p (matScale (naturalPoint p)
      (matScale (naturalPoint p) T N N) N N) N N) :
    Γ ⊢[PRAAx] matDivisible p one T N N := by
  have v := multiply_residue hp h
  have u := cancel_residue hp a b d (matScale_canonical _ _ _ _) (multiply_residue hp v) t
  have w := cancel_residue hp a b d (matScale_canonical _ _ _ _) v
    (strip_scale hp (matScale_canonical _ _ _ _) u)
  exact cancel_residue hp a b d hc h (strip_scale hp hc w)

#print axioms strip_scale
#print axioms cancel_residue
#print axioms multiply_residue
#print axioms cancel_poles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
