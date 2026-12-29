import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorCentralizer

/-! # Restriction of a tensor action to a commutant

The action Z ↦ XZY on matrices is cut down to the matrices
commuting with A. Its trace is bilinear in the two arguments.
We can vary the left factor while leaving the right one fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (commutes flip commute_mul power projectedTrace)
open RationalIndependentColumns (idempotent product_idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq)
open RationalMetricTraceInequalities (selfAdjoint)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A X Y T m : PTm n}

def cutPair (G A X Y m : PTm n) :=
  let d := m*m
  matMul (pair X Y m) (equalizer G A m) d d d

def cutTrace (G A X Y m : PTm n) := matTrace (cutPair G A X Y m) (m*m)

ipra_subst cutPair [subst_matMul,subst_pair,subst_equalizer,PTm.subst_mul]
ipra_subst cutTrace [subst_matTrace,subst_cutPair,PTm.subst_mul]

theorem cutPair_idempotent
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m)
    (hx : Γ ⊢[PRAAx] idempotent X m) (hy : Γ ⊢[PRAAx] idempotent Y m)
    (xa : Γ ⊢[PRAAx] commutes X A m) (ya : Γ ⊢[PRAAx] commutes Y A m) :
    Γ ⊢[PRAAx] idempotent (cutPair G A X Y m) (m*m) :=
  product_idempotent (pair_idempotent hx hy) (equalizer_projector gs gp ha).andE₁
    (pair_commutes_equalizer G xa ya)

theorem cutPair_commutes (G Y : PTm n)
    (ta : Γ ⊢[PRAAx] commutes T A m) (xt : Γ ⊢[PRAAx] commutes X T m) :
    Γ ⊢[PRAAx] commutes (cutPair G A X Y m) (left T m) (m*m) :=
  flip (commute_mul (flip (pair_commutes_left Y xt)) (left_commutes_equalizer G ta))

theorem left_mul_cutPair (T G A X Y m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (left T m) (cutPair G A X Y m) d d d)
      (cutPair G A (matMul T X m m m) Y m) d d :=
  matMul_replace_left _ _ (left_mul_pair T X Y m)

theorem projected_cutPair (T G A X Y m j : PTm n) :
    Γ ⊢[PRAAx] projectedTrace (left T m) (cutPair G A X Y m) (m*m) j ≐
      cutTrace G A (matMul (power T m j) X m m m) Y m :=
  matTrace_congr_matEq (matEq_trans (matMul_congr_left _ _ _ _ (left_power T m j))
    (left_mul_cutPair _ _ _ _ _ _))

#print axioms cutPair_idempotent
#print axioms cutPair_commutes
#print axioms left_mul_cutPair
#print axioms projected_cutPair

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
