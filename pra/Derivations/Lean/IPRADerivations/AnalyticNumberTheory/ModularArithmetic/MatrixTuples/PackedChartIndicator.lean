import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartBit
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-! # Pulling a point indicator back through a scaled lattice

The chart code is meaningful only when the input preserves the scaled
lattice. Including that test gives an equality of bits on every
well-formed input, so the identity can be used directly in a sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit band band_bit band_iff)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (bits_equal)
open RationalMatrixAlgebra (integralRect subst_integralRect wellFormedRect isEq isEq_cases
  eq_of_isEq_one isEq_of_eq)
open RationalSlicedFrame (integralRectB formula_integralRectB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K i : PTm n}

private def scaledTest : BFm 3 := integralRectB (var 0) (var 1) (var 2) (var 2)

def squareIntegralBit (p K m : PTm n) := bit scaledTest ![p,K,m]

ipra_subst squareIntegralBit [bit_subst]

def pieceIntegralBit (p a m z K : PTm n) :=
  squareIntegralBit p (pieceScaled p a m z K) m

ipra_subst pieceIntegralBit [subst_squareIntegralBit,subst_pieceScaled]

theorem pieceIntegralBit_cases (p a m z K : PTm n) :
    Γ ⊢[PRAAx] Bit (pieceIntegralBit p a m z K) :=
  bit_cases scaledTest ![p,pieceScaled p a m z K,m]

theorem pieceIntegralBit_iff (p a m z K : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (pieceIntegralBit p a m z K ≐ one)
      (integralRect p (pieceScaled p a m z K) m m) := by
  have spec := bounded_reflection (Γ := Γ) scaledTest ![p,pieceScaled p a m z K,m]
  rw [scaledTest,formula_integralRectB,subst_integralRect] at spec
  exact spec

theorem chartIndicator_eq (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hk : Γ ⊢[PRAAx] wellFormedRect K m m) (X w : PTm n) :
    Γ ⊢[PRAAx] band (pieceIntegralBit p a m (fstT w) K)
      (chartBit F G B p a m L x X i w (pieceCode p a m (fstT w) K)) ≐
      band (splitBit F G B p a m L x K i w) (isEq (localPack p one m m K) X) := by
  let j := pieceCode p a m (fstT w) K
  have integral := pieceIntegralBit_cases (Γ := Γ) p a m (fstT w) K
  have chart := chartBit_cases (Γ := Γ) F G B p a m L x X i w j
  have row := splitBit_cases (Γ := Γ) F G B p a m L x K i w
  have point := isEq_cases (Γ := Γ) (localPack p one m m K) X
  refine bits_equal _ _ (band_bit integral chart) (band_bit row point) ?_
  refine (band_iff integral chart).iffTrans ?_
  have a₁ := pieceIntegralBit_iff (Γ := Γ) p a m (fstT w) K
  have a₂ := chartBit_iff (Γ := Γ) F G B p a m L x X i w j
  have pull := chartHit_iff hp tab hi hk X w
  have right := band_iff row point
  refine .andI ?_ ?_
  · ipra_enter [on] with [a₁,a₂,pull,right]
    have hit := pull.iffMp (.andI (a₁.iffMp on.andE₁) (a₂.iffMp on.andE₂))
    exact right.iffMpr (.andI hit.andE₁ (isEq_of_eq hit.andE₂))
  ipra_enter [on] with [a₁,a₂,pull,right]
  ipra_obtain ⟨pass,eq⟩ := right.iffMp on
  have hit := pull.iffMpr (.andI pass (eq_of_isEq_one eq))
  exact .andI (a₁.iffMpr hit.andE₁) (a₂.iffMpr hit.andE₂)

#print axioms pieceIntegralBit_cases
#print axioms pieceIntegralBit_iff
#print axioms chartIndicator_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
