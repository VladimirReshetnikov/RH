import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRankSplit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTracePiece
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicProjector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFamilyTraceSeparation

/-! # A single projector test for a finite signature class

Choose a depth covering the dimension and the differences of the
power traces in a finite family. A projector test at a representative
then supplies the trace split at every integral member of its class.
The first m entries suffice for this transfer. The additional a
entries allow the same keys to test higher powers of block actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixHorner (projectorTest subst_projectorTest coefficientsIntegral
  subst_coefficientsIntegral scalarHorner)
open RationalMatrixValuation (familyTraceSeparation subst_familyTraceSeparation
  sameTraces_of_family_signature traceSignature_prefix traceSignature subst_traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {p a m L i j x d y r A : PTm n}

def splitDepth (G : PTm 2) (m L x : PTm n) := m + familyTraceSeparation G m m L x

def splitKey (G : PTm 2) (p a m x i : PTm n) :=
  traceSignature p (pieceDepth a) m (m+a) (inst2 G i x)

def splitTest (F : PTm 2) (p a m A d y r : PTm n) :=
  le one r ⋏ lt r m ⋏ coefficientsIntegral F p d y ⋏
    projectorTest F A m d y (natCode (pw p a)) (natCode (pw p a*r))

ipra_subst splitDepth [subst_familyTraceSeparation]
ipra_subst splitKey [subst_traceSignature,subst_pieceDepth,subst_inst2]
ipra_subst splitTest [subst_coefficientsIntegral,subst_projectorTest,subst_natCode,subst_ap2]

theorem splitTest.split (hp : Γ ⊢[PRAAx] prime p)
    (depth : Γ ⊢[PRAAx] le (splitDepth G m L x) a)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j L)
    (ia : Γ ⊢[PRAAx] integralRect p (inst2 G i x) m m)
    (ib : Γ ⊢[PRAAx] integralRect p (inst2 G j x) m m)
    (h : Γ ⊢[PRAAx] splitTest F p a m (inst2 G i x) d y r)
    (e : Γ ⊢[PRAAx] splitKey G p a m x i ≐ splitKey G p a m x j) :
    Γ ⊢[PRAAx] traceSplit p a m (scalarHorner F (inst2 G j x) m d y (succ d)) := by
  ipra_obtain ⟨hr,hrm,_,test⟩ := h
  have cap := le_trans (le_add_right m (familyTraceSeparation G m m L x)) depth
  have small := lt_of_le_of_lt (le_trans cap (le_add_right a (a+(a+one)))) (Valuation.lt_pw hp.andE₁ _)
  have high : Γ ⊢[PRAAx] le (familyTraceSeparation G m m L x) (pieceDepth a) :=
    le_trans (le_add_left _ m) (le_trans depth (le_add_right a _))
  have traces := sameTraces_of_family_signature hp hi hj ia ib high
    (traceSignature_prefix hp (le_add_right m a) e)
  have t := projectorTest.apply (le_trans hr (le_of_lt hrm)) test traces
  exact traceSplit_of_projector hp hr hrm small t.andE₁ t.andE₂

#print axioms splitTest.split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
