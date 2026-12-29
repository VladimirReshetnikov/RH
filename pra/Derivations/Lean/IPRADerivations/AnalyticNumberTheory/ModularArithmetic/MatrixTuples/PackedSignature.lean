import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSampleTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature

/-! # Central signatures read from scaled codes

The first N power traces can be read in the unscaled coordinates
of the stored word. The resulting key is cyclic on all pairs of
packed matrices. Neither the selected polynomial nor the frame is
an argument of the key. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)
open RationalMatrixValuation (traceSignature subst_traceSignature traceSignature_ext subst_traceDigit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k s m X Y a d y z W T K : PTm n}

def liftedSignature (p k s m N X : PTm n) :=
  traceSignature p s m N (rationalLift (pw p k) m m X)

ipra_subst liftedSignature [subst_traceSignature,subst_rationalLift,subst_ap2]

theorem liftedSignature_cyclic (N : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le s k)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m))
    (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m)) :
    let q := pw p k
    Γ ⊢[PRAAx] liftedSignature p k s m N (mul q m m m X Y) ≐
      liftedSignature p k s m N (mul q m m m Y X) := by
  refine traceSignature_ext ?_
  ipra_enter [_i] with [hp,hs,hx,hy] using [Fermat.subst_prime,subst_size,subst_mul,
    subst_rationalLift,subst_traceDigit,subst_ap2]
  exact liftedPowerTrace_cyclic (succ (var 0)) hp hs hx hy

theorem shearPiece.signature (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    Γ ⊢[PRAAx] liftedSignature p (a+pieceDepth a) (pieceDepth a) m N (pieceCode p a m z K) ≐
      traceSignature p (pieceDepth a) m N K := by
  refine .eqSymm (traceSignature_ext ?_)
  ipra_enter [_i] with [hp,hf,h] using [Fermat.subst_prime,subst_coefficientsIntegral,
    subst_shearPiece,subst_rationalLift,subst_pieceDepth,subst_pieceCode,subst_traceDigit,subst_ap2]
  exact shearPiece.powerTraceResidue (succ (var 0)) hp hf h

#print axioms liftedSignature_cyclic
#print axioms shearPiece.signature

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
