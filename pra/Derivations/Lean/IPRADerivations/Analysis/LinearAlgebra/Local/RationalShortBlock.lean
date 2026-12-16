import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCompletionGain
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SignedBlocks

/-! # Local gain computed from the original short block

Only the dimensions, initial columns and local rows appear on the
lower side. The bound holds for the same coordinate completion at
every prime, even when the local rows vary with the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero ratio)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat subst_subMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalLattice (hasFullColRank subst_hasFullColRank subst_rowLatticeVal)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch completeBasis completeBasisGain
  completeBasis_rank_eq_m completeBasis_nonzero_det)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gain_at_dimension (p B V T M N u c b idx : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le N M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (dim : Γ ⊢[PRAAx] N ≐ u+c)
    (basis : Γ ⊢[PRAAx] nonzero (determinant B N))
    (first : Γ ⊢[PRAAx] matEq (subMat B zero zero N u) V N u)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B (identityMat N) N u idx c N)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) T M N) M N) :
    Γ ⊢[PRAAx] hasFullColRank p (matMul T V M N u) M u ⋏
      zle (shortGain p T V M N u (PTm.monus N u) b) (gramGain p T B M u c (bestShift p T B M u c)) := by
  ipra_rw [dim] at size
  ipra_rw [dim] at rank using [subst_hasFullColRank]
  ipra_rw [dim] at basis using [subst_nonzero,subst_determinant]
  ipra_rw [dim] at first using [subst_matEq,subst_subMat]
  ipra_rw [dim] at sel using [subst_absorbIdxMatch,subst_identityMat]
  ipra_rw [dim] at int using [subst_integralRect,subst_scaleMat]
  unfold shortGain
  ipra_rw [dim,add_monus' c u] using [subst_hasFullColRank,subst_matMul,subst_zle,
    ZT.subst_sub,ZT.subst_ofNat,subst_rowLatticeVal,PTm.subst_monus]
  exact completion_gain p B V T M u c b idx hp size rank basis first sel int

theorem completed_gain (p H V T M N u b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le N M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (sym : Γ ⊢[PRAAx] symmetric H N)
    (piv : Γ ⊢[PRAAx] positivePivots H N)
    (short : Γ ⊢[PRAAx] positivePivots (metricGram H V N u) u)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) T M N) M N) :
    let B := completeBasis H V N u
    let c := completeBasisGain H V N u
    Γ ⊢[PRAAx] hasFullColRank p (matMul T V M N u) M u ⋏
      zle (shortGain p T V M N u (PTm.monus N u) b) (gramGain p T B M u c (bestShift p T B M u c)) := by
  intro B c
  have h := (completeBasis_rank_eq_m H V N u sym piv short).andE₂
  exact gain_at_dimension p B V T M N u c b _ hp size rank h.andE₁
    (completeBasis_nonzero_det _ _ _ _ sym piv short)
    h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ int

#print axioms completed_gain

end LeanProofs.IPRA.Analysis.RationalGramDefect
