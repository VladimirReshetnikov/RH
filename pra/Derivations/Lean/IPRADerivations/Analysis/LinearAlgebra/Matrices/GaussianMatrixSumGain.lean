import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOperatorEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricSumBound

/-! # Squared operator bounds for rectangular Gaussian sums

Realification commutes with the entrywise Gaussian sum on the requested
rectangle. The rational sum estimate applies with the same radii, even
when the matrices have different input and output dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalInnerInverse (matSum_zero_rect matSum_succ_rect)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (subst_scaleMat)
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalPositiveDefiniteEquivalence (subst_loewnerLe)
open RationalSumOperator (eachRationalBound identity_sum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k M N i x y R K : PTm n} {F W : PTm 2}

def rectangularRows (F : PTm 2) : PTm 2 :=
  let mk := sndT (var 1)
  realified (inst2 F (var 0) (fstT (var 1))) (fstT mk) (sndT mk)

theorem rectangularRows_at (F : PTm 2) (y m k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rectangularRows F) i (pairT y (pairT m k)) ≐
      realified (inst2 F i y) m k := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT y (pairT m k)] (rectangularRows F) ≐ _
  simp only [rectangularRows,subst_realified,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_realified,subst_inst2]

theorem realified_matrixSum (F : PTm 2) (N y : PTm n)
    (hm : Γ ⊢[PRAAx] le (m*two) M) (hk : Γ ⊢[PRAAx] le (k*two) M) :
    Γ ⊢[PRAAx] matEq (matSum (rectangularRows F) N (pairT y (pairT m k)) M)
      (realified (matrixSum F N y m k) m k) (m*two) (k*two) := by
  ipra_binduct N using [subst_matEq,subst_matSum,subst_realified,subst_matrixSum]
  · exact matEq_trans (matSum_zero_rect _ _ hm hk) (matEq_symm (realified_matrixSum_zero F y m k))
  · ipra_step [ih] with [hm,hk] using [subst_matEq,subst_matSum,subst_realified,subst_matrixSum]
    refine matEq_trans (matSum_succ_rect _ _ _ hm hk) ?_
    exact matEq_trans (matAdd_congr_matEq ih (matEq_of_eq (rectangularRows_at _ _ _ _ _)))
      (matEq_symm (realified_matrixSum_succ _ _ _ _ _))

def eachSquaredGain (F W : PTm 2) (N y x m k R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let a := inst2 W (var 0) (Syn.shift x)
    squaredGain (inst2 F (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift k)
      (multiply (Syn.shift R) (multiply a a)))

ipra_subst eachSquaredGain [Syn.shift_subst,Syn.subst_shift,subst_squaredGain,subst_inst2,subst_multiply]

theorem eachSquaredGain_at (h : Γ ⊢[PRAAx] eachSquaredGain F W N y x m k R)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let w := inst2 W i x
    Γ ⊢[PRAAx] squaredGain (inst2 F i y) m k (multiply R (multiply w w)) := by
  dsimp only
  ipra_elim h at i with [hi] using [eachSquaredGain,subst_squaredGain,subst_inst2,subst_multiply]

theorem eachSquaredGain_realified (h : Γ ⊢[PRAAx] eachSquaredGain F W N y x m k R) :
    Γ ⊢[PRAAx] eachRationalBound (rectangularRows F) W N (pairT y (pairT m k)) x
      (identityMat (m*two)) (identityMat (k*two)) (m*two) (k*two) R := by
  unfold eachRationalBound
  ipra_enter [hi] with [h] using [subst_loewnerLe,subst_metricGram,subst_identityMat,
    subst_scaleMat,subst_inst2,subst_multiply,subst_eachSquaredGain]
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_of_eq (rectangularRows_at _ _ _ _ _).eqSymm)) (matEq_refl _ _ _) (eachSquaredGain_at h hi)

theorem squaredGain_matrixSum (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (cap : Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.sum W N x) K)
    (h : Γ ⊢[PRAAx] eachSquaredGain F W N y x m k R) :
    Γ ⊢[PRAAx] squaredGain (matrixSum F N y m k) m k (multiply R (multiply K K)) := by
  have hm := le_add_right (Γ := Γ) (m*two) (k*two)
  have hk := le_add_left (Γ := Γ) (k*two) (m*two)
  have bound := identity_sum_bound hm hk hr rows cap (eachSquaredGain_realified h)
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _)
    (realified_matrixSum F N y hm hk)) (matEq_refl _ _ _) bound

#print axioms rectangularRows_at
#print axioms realified_matrixSum
#print axioms subst_eachSquaredGain
#print axioms eachSquaredGain_at
#print axioms eachSquaredGain_realified
#print axioms squaredGain_matrixSum

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
