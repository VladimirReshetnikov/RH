import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockPrecision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Local divisibility of individual blocks and their values -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockSchur (blk subst_blk blk_congr_matEq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algCoords blockMetric blk_mul_blockMetric_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A X U V h i j a : PTm n}

theorem divides_block (d : Γ ⊢[PRAAx] leftDivides p (blockMetric A U h) X (U*h) (V*h))
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) :
    Γ ⊢[PRAAx] leftDivides p A (blk X i j h) h h := by
  unfold leftDivides at d
  ipra_obtain ⟨iy,e⟩ := d with [hi,hj] using [subst_leftDivides,subst_blk]
  unfold leftDivides
  ipra_witness (blk (var 0) (Syn.shift i) (Syn.shift j) (Syn.shift h)) using
    [subst_integralRect,subst_matEq,subst_matMul]
  exact .andI (integralRect_blk iy hi hj) (matEq_trans (blk_congr_matEq e hi hj)
    (blk_mul_blockMetric_left _ _ _ _ _ _ _ hi hj))

theorem divides_mul_right {r m k Y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (iy : Γ ⊢[PRAAx] integralRect p Y m k) (d : Γ ⊢[PRAAx] leftDivides p A X r m) :
    Γ ⊢[PRAAx] leftDivides p A (matMul X Y r m k) r k := by
  unfold leftDivides at d
  ipra_obtain ⟨iz,e⟩ := d with [hp,iy] using [subst_leftDivides,subst_matMul,subst_prime,subst_integralRect]
  unfold leftDivides
  ipra_witness (matMul (var 0) (Syn.shift Y) (Syn.shift r) (Syn.shift m) (Syn.shift k)) using
    [subst_integralRect,subst_matEq,subst_matMul]
  exact .andI (integralRect_matMul _ _ _ _ _ _ hp iz iy)
    (matEq_trans (matMul_congr_left _ _ _ _ e) (matMul_assoc _ _ _ _ _ _ _))

theorem divides_value (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p a h one)
    (d : Γ ⊢[PRAAx] leftDivides p A X h h) :
    Γ ⊢[PRAAx] leftDivides p A (algCoords X a h) h one :=
  divides_mul_right hp ia d

#print axioms divides_block
#print axioms divides_mul_right
#print axioms divides_value

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
