import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFit
import IPRADerivations.Core.OffsetOrder

/-! # A common stopping index for traces against powers

The list starts at the identity. Its first span plateau gives an
index p ≤ m² depending only on B and m. Any two trace functionals
agreeing on degrees below p agree at p, even when B is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPowerFit

open_ipra
open RationalEqualizerTrace (moment sameMoments sameMoments_at subst_sameMoments)
open RationalMatrixAlgebra (subst_matMul)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open RationalOperatorColumns (plateau subst_plateau plateau_le traceAgreement extend_tests)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X Y m N : PTm n}

def powerPlateau (B m : PTm n) := plateau (powers false) m one (pairT B m)

ipra_subst powerPlateau [subst_plateau,subst_pairT]

theorem powerPlateau_le (B m : PTm n) :
    Γ ⊢[PRAAx] le (powerPlateau B m) (m*m) :=
  le_congr (.eqRefl _) (Common.mul_one_right (m*m)) (plateau_le (powers false) m one (pairT B m))

theorem initial_agreement (h : Γ ⊢[PRAAx] sameMoments B X Y m N) :
    Γ ⊢[PRAAx] traceAgreement (powers false) X Y m N (pairT B m) := by
  dsimp only [traceAgreement]
  ipra_enter [hi] with [h] using [subst_sameMoments,subst_matTrace,subst_matMul,subst_inst2,subst_pairT]
  ipra_rw [initial_at] using [subst_matTrace,subst_matMul]
  exact sameMoments_at h hi

theorem plateau_moment (h : Γ ⊢[PRAAx] sameMoments B X Y m (powerPlateau B m)) :
    Γ ⊢[PRAAx] moment B X m (powerPlateau B m) ≐ moment B Y m (powerPlateau B m) := by
  have tests := initial_agreement h
  unfold powerPlateau at tests
  exact initial_moment_at (extend_tests one tests) (Order.le_of_eq (succ_eq_add_one _))

#print axioms powerPlateau_le
#print axioms initial_agreement
#print axioms plateau_moment

end LeanProofs.IPRA.Analysis.RationalPowerFit
