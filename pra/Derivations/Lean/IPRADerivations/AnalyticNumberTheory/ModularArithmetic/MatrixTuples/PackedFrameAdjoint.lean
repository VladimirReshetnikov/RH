import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLocalConjugation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameAdjoint

/-! # The packed adjoint fixes both maps of a scaled frame

The same integral changes of basis work at every positive precision.
Packing the two rational identities gives exact equalities of codes. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 20800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matEq matMul integralRect unimodular)
open RationalMatrixTranspose (integralRect_transpose)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (plane frameGram frameDualGram frameGram_unimodular frameScale_integral
  frameScale_clear_integral frameScale_adjoint returnScale returnScale_adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m J H A e i b r B C D U : PTm n}

theorem localPack_adjoint (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (g : Γ ⊢[PRAAx] unimodular p J H m) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (e : Γ ⊢[PRAAx] matEq A
      (matMul (matMul J (GaussianRationalRowIndependence.transpose A m m) m m m) H m m m) m m) :
    Γ ⊢[PRAAx] adjoint (pw p k) m (localPack p k m m J) (localPack p k m m H)
      (localPack p k m m A) ≐ localPack p k m m A := by
  have eq := localPack_conjugate k hp g.andE₁ g.andE₂.andE₁
    (integralRect_transpose _ _ _ _ ia) ia e
  ipra_rw [localPack_transpose k m m A hp] at eq using [subst_conjugate]
  exact eq.eqSymm

theorem localPack_frame_adjoint (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (x : Γ ⊢[PRAAx] plane p e i A m b r B C D U) :
    let q := pw p k
    let J := localPack p k m m (frameGram B D m b r)
    let H := localPack p k m m (frameDualGram C U m b r)
    let P := localPack p k m m (RationalSlicedFrame.frameScale (natCode (pw p a)) B C D U m b r)
    let R := localPack p k m m (returnScale p a B C D U m b r)
    Γ ⊢[PRAAx] basisChange q m J H ⋏ adjoint q m J H P ≐ P ⋏ adjoint q m J H R ≐ R := by
  have g := frameGram_unimodular hp x
  exact .andI (localPack_basisChange hp hk g) (.andI
    (localPack_adjoint k hp g (frameScale_integral a hp x) (frameScale_adjoint (natCode (pw p a)) x))
    (localPack_adjoint k hp g (frameScale_clear_integral a hp x) (returnScale_adjoint a x)))

#print axioms localPack_adjoint
#print axioms localPack_frame_adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
