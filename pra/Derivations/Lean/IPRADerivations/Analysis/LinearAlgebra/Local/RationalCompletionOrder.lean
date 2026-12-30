import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedMetric

/-! # A lower bound on the order of a coordinate completion

Local rows T may be chosen after the completion is fixed. The basis
itself disappears from the lower bound. Only the initial columns,
the local rows and their common denominator are used. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantValuation (det_val_of_matEq)
open RationalLiftCompression (full_of_gram)
open RationalLocalClearing (restrictionCost)
open RationalMeasuredLattice (metric_floor)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalLocalInversion (scaleMat)
open RationalLocalLattice (hasFullColRank subst_hasFullColRank rowLatticeVal local_rank width_le)
open RationalLocalOptimalCarry (filtered_stack_det_floor)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (completeBasis completeBasis_rank_eq_m
  completeBasis_nonzero_det)
open RationalPrimeValuation (value subst_value nonzero subst_nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric positivePivots)
open PolynomialBisection (zle_congr zle_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B T M N u c b H X : PTm n}

theorem gain_le_order (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (size : Γ ⊢[PRAAx] le N M) (rank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (dim : Γ ⊢[PRAAx] N ≐ u+c) (basis : Γ ⊢[PRAAx] nonzero (determinant B N)) :
    Γ ⊢[PRAAx] zle (gramGain p T B M u c t) (value p (determinant B N)) := by
  ipra_rw [dim] at size
  ipra_rw [dim] at rank using [subst_hasFullColRank]
  ipra_rw [dim] at basis using [subst_nonzero,subst_determinant]
  have split := det_val_of_matEq hp (matEq_symm (matEq_hcat_subMat B (u+c) u c)) basis
  have floor := filtered_stack_det_floor p T _ _ M u c t hp size rank split.andE₁
  have same : Γ ⊢[PRAAx] ZT.eq (value p (determinant B N)) (value p (determinant B (u+c))) := by
    ipra_rw [dim] using [ZT.subst_eq,subst_value,subst_determinant]
    exact ZT.eq_refl _
  exact zle_congr rfl ((ZT.toZ_eq split.andE₂).trans (ZT.toZ_eq same).symm) floor

theorem completion_order (hp : Γ ⊢[PRAAx] prime p)
    (size : Γ ⊢[PRAAx] le N M) (rank : Γ ⊢[PRAAx] hasFullColRank p T M N)
    (sym : Γ ⊢[PRAAx] symmetric H N)
    (piv : Γ ⊢[PRAAx] positivePivots H N)
    (short : Γ ⊢[PRAAx] positivePivots (metricGram H X N u) u)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) T M N) M N) :
    let B := completeBasis H X N u
    Γ ⊢[PRAAx] hasFullColRank p (matMul T X M N u) M u ⋏
      zle (rowLatticeVal p (matMul T X M N u) M u)
        (value p (determinant B N) + rowLatticeVal p T M N + ZT.ofNat (PTm.monus N u*b)) := by
  intro B
  have gain := completed_gain p H X T M N u b hp size rank sym piv short int
  have dim := (completeBasis_rank_eq_m H X N u sym piv short).andE₂.andE₁
  have nz := completeBasis_nonzero_det H X N u sym piv short
  have h := zle_trans gain.andE₂ (gain_le_order _ hp size rank dim nz)
  refine .andI gain.andE₁ ?_
  unfold shortGain at h
  ipra_zle zsl h

theorem completed_lift_order {D Z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram D Z M N) N))
    (sym : Γ ⊢[PRAAx] symmetric H N)
    (piv : Γ ⊢[PRAAx] positivePivots H N)
    (short : Γ ⊢[PRAAx] positivePivots (metricGram H X N u) u)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) Z M N) M N) :
    let B := completeBasis H X N u
    let W := matMul Z X M N u
    Γ ⊢[PRAAx] le u M ⋏ hasFullColRank p W M u ⋏
      zle (ZT.ofNat two * rowLatticeVal p W M u)
        (value p (determinant (metricGram D Z M N) N) + ZT.ofNat two * value p (determinant B N)
          + ZT.ofNat (restrictionCost p D Z M M N) + ZT.ofNat (two * (PTm.monus N u * b))) := by
  intro B W
  have hz := full_of_gram nz
  have dim := (completeBasis_rank_eq_m H X N u sym piv short).andE₂.andE₁
  have width := le_trans (le_congr (.eqRefl _) dim.eqSymm (le_add_right _ _)) (width_le hz)
  have form := metric_floor hp nz
  have rows := completion_order hp (width_le hz) (local_rank hp hz) sym piv short int
  refine .andI width (.andI rows.andE₁ ?_)
  ipra_zle [two,one] zsl form + 2 * zsl rows.andE₂

#print axioms gain_le_order
#print axioms completion_order
#print axioms completed_lift_order

end LeanProofs.IPRA.Analysis.RationalGramDefect
