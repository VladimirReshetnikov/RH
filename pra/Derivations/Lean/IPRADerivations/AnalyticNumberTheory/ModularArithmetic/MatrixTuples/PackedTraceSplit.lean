import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceCongruence

/-! # Detect a proper shear frame by two scalar trace tests

For a polynomial value A satisfying A² = pᵃ A to twice the
working precision, test only its trace against 0 and pᵃ m.
These scalar tests supply the two nontriviality hypotheses of
the finite Smith cut. They are imposed on the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 21900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalMatrixAlgebra (matMul subst_matMul integralRect)
open RationalMatrixHorner (scalarHorner scalarHorner_integral coefficientsIntegral)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalMatrixValuation (modAt subst_modAt trace_nontrivial)
open RationalPrimeSumFloor (atLeast subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m A d y K : PTm n}

def traceSplit (p a m A : PTm n) :=
  let k := pieceDepth a
  let H := natCode (pw p a)
  let t := matTrace A m
  modAt p (k+k) (matMul A A m m m) (scaleMat H A m m) m m ⋏
    neg (atLeast p (ZT.ofNat k) t) ⋏
    neg (atLeast p (ZT.ofNat k) (RationalDivision.subtract t (natCode (pw p a*m))))

ipra_subst traceSplit [subst_modAt,subst_matMul,subst_scaleMat,subst_natCode,subst_pieceDepth,
  subst_atLeast,subst_matTrace,RationalDivision.subst_subtract,subst_ap2]

theorem traceSplit.choice (hp : Γ ⊢[PRAAx] prime p) (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (h : Γ ⊢[PRAAx] traceSplit p a m A) :
    Γ ⊢[PRAAx] lt (shearChoice p a (a+one) A m) (shearCandidateSize p a (a+one) m) := by
  ipra_obtain ⟨sq,nz,proper⟩ := h
  have t := trace_nontrivial (k := pieceDepth a) (c := pw p a) hp nz proper
  exact shearChoice_exists (e := a) (k := a+one) hp ia sq t.andE₁ t.andE₂

theorem traceSplit.polynomial (hp : Γ ⊢[PRAAx] prime p) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] traceSplit p a m (scalarHorner F K m d y (succ d))) :
    Γ ⊢[PRAAx] lt (polynomialChoice F p a m d y K) (shearCandidateSize p a (a+one) m) :=
  traceSplit.choice hp (scalarHorner_integral F _ hp ik hf) h

#print axioms traceSplit.choice
#print axioms traceSplit.polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
