import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOrbit

/-! # A scaled sum of matrix powers

The i-term sum has coefficient r^(i−1−j) on P^j. Adding the
latest power with coefficient one avoids division by r. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_zero integer_add integer_power)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledStart : PTm 1 := zeroMat (sndT (var 0)) (sndT (var 0))

private def scaledNext : PTm 3 :=
  let d := sndT (var 2)
  let P := fstT (fstT (var 2))
  let r := sndT (fstT (var 2))
  matAdd (scaleMat (natCode r) (var 1) d d) (power P d (var 0)) d d

def scaledOrbit (P d r i : PTm n) :=
  ap2 (rec2 scaledStart scaledNext) i (pairT (pairT P r) d)

ipra_subst scaledOrbit

theorem scaledOrbit_zero (P d r : PTm n) :
    Γ ⊢[PRAAx] scaledOrbit P d r zero ≐ zeroMat d d := by
  ipra_eval [scaledOrbit,scaledStart,subst_zeroMat]

theorem scaledOrbit_succ (P d r i : PTm n) :
    Γ ⊢[PRAAx] scaledOrbit P d r (succ i) ≐
      matAdd (scaleMat (natCode r) (scaledOrbit P d r i) d d) (power P d i) d d := by
  ipra_eval [scaledOrbit,scaledNext,subst_matAdd,subst_scaleMat,subst_natCode,subst_power]

theorem scaledOrbit_integer (r i : PTm n) {P d : PTm n} (ip : Γ ⊢[PRAAx] integerRect P d d) :
    Γ ⊢[PRAAx] integerRect (scaledOrbit P d r i) d d := by
  ipra_binduct i using [subst_integerRect,subst_scaledOrbit]
  · ipra_rw [scaledOrbit_zero] using [subst_integerRect]
    exact integer_zero _ _
  · ipra_step [ih] with [ip] using [subst_integerRect,subst_scaledOrbit]
    ipra_rw [scaledOrbit_succ] using [subst_integerRect]
    exact integer_add (integer_scale _ ih) (integer_power _ ip)

#print axioms subst_scaledOrbit
#print axioms scaledOrbit_zero
#print axioms scaledOrbit_succ
#print axioms scaledOrbit_integer

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
