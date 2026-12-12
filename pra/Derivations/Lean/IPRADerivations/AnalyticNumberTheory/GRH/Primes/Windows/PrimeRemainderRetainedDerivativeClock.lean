import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRealChart
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogPrefixAgreement
import IPRADerivations.Core.OrderTactics

/-! Independent dyadic clocks for comparing a retained derivative with
a first logarithmic Dirichlet moment at a fixed strict-right argument. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedDerivativeClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderRetainedRealChart (stepCost)
open RawCharacterFractionalLogName (tailIndex)
open RawCharacterFractionalLogTail (stage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logPrecision (r : PTm n) : PTm n := r+num 4

def rate (b : PTm n) : PTm n := two*b

def tailOffset (r b : PTm n) : PTm n := r+num 6+rate b+two+tailIndex (logPrecision r) one b

def halfHeight (r q J b : PTm n) : PTm n :=
  binaryLength (rate b*(num 8+tailOffset r b))+binaryLength (stepCost q J)+r+num 6

def height (r q J b : PTm n) : PTm n := two*halfHeight r q J b

def stepExponent (r q J b : PTm n) : PTm n := num 4*height r q J b

def stepDen (r q J b : PTm n) : PTm n := unit (stepExponent r q J b)

def valuePrecision (r q J b : PTm n) : PTm n := stepExponent r q J b+(r+num 6)

def shell (r q J b : PTm n) : PTm n := stepExponent r q J b+tailOffset r b

def cutoffBits (r q J b : PTm n) : PTm n := shell r q J b*rate b

def cutoff (r q J b : PTm n) : PTm n := unit (cutoffBits r q J b)

def rowCost (N B : PTm n) : PTm n := num 34*N+num 28*(one+B)

def precisionFloor (r q J b : PTm n) : PTm n :=
  logPrecision r+binaryLength (stepDen r q J b*rowCost (cutoff r q J b) (cutoffBits r q J b))

theorem cutoff_is_rate (r q J b : PTm n) :
    Γ ⊢[PRAAx] cutoff r q J b ≐ GaussianDyadicRowTail.cutoff (rate b) (shell r q J b) :=
  .eqRefl _

theorem cutoff_pays_log (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (stage (tailIndex (logPrecision r) one b) one b) (cutoff r q J b) := by
  let s := tailIndex (logPrecision r) one b
  have paid : Γ ⊢[PRAAx] le s (shell r q J b) :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  exact unit_monotone (mul_le_mul_right (rate b) paid)

theorem value_tail_pays (r q J b : PTm n) :
    Γ ⊢[PRAAx] le ((two*(two*unit (rate b)))*unit (valuePrecision r q J b)) (unit (shell r q J b)) := by
  let s := valuePrecision r q J b
  let R := rate b
  have e : Γ ⊢[PRAAx] (two*(two*unit R))*unit s ≐ unit ((s+R)+two) := by
    have a : Γ ⊢[PRAAx] (two*(two*unit R))*unit s ≐ (unit s*unit R)*num 4 := by ipra_ring
    exact a.eqTrans ((congrMul (pw_add two s R).eqSymm (pw_numeral 2 2).eqSymm).eqTrans
      (pw_add two (s+R) two).eqSymm)
  exact le_congr e.eqSymm (.eqRefl _)
    (unit_monotone (by ipra_le! using [s, R, shell, tailOffset, valuePrecision, stepExponent, height, halfHeight]))

private theorem height_large (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (r+num 6) (height r q J b) := by
  ipra_le! using [height, halfHeight]

private theorem cutoff_height_paid (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (cutoffBits r q J b) (unit (height r q J b)) := by
  let R := rate b
  let L := tailOffset r b
  let H := halfHeight r q J b
  let X := R*(num 8+L)
  let U := unit H
  let B := cutoffBits r q J b
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos using [H, halfHeight]
  have hu : Γ ⊢[PRAAx] le H U := le_trans (le_succ_self H) (RationalClosure.succ_le_two_pow H)
  have hw : Γ ⊢[PRAAx] le (binaryLength X) H :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have hX := le_trans (binary_length_correct (Γ := Γ) X).andE₁ (unit_monotone hw)
  have paid : Γ ⊢[PRAAx] le B (X*H) := by
    ipra_le! with [hH] using [B, cutoffBits, shell, stepExponent, height, halfHeight, R, L, H, X]
  exact le_trans paid (le_congr (.eqRefl _) ((pw_add two H H).eqSymm.eqTrans
    (congrAp2 powF (by unfold height; dsimp only [H]; ipra_ring) (.eqRefl _))) (Common.mul_le_mul hX hu))

theorem cutoff_bits_le_step (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (cutoffBits r q J b) (stepDen r q J b) :=
  le_trans (cutoff_height_paid r q J b) (unit_monotone (by ipra_le! using [stepExponent, height, halfHeight]))

/-- The dyadic height of the finite prefix remains small enough to pay the
entire harmonic divided-difference error in the same step denominator. -/
theorem mesh_pays_prefix (r q J b : PTm n) :
    let B := cutoffBits r q J b
    Γ ⊢[PRAAx] le ((two*(B*B)*(one+B))*unit (logPrecision r)) (stepDen r q J b) := by
  intro B
  let h := height r q J b
  let U := unit h
  let s := logPrecision r
  have small := cutoff_height_paid (Γ := Γ) r q J b
  have onePlus : Γ ⊢[PRAAx] le (one+B) (two*U) := by ipra_le! with [unit_positive h, small] using [B, U]
  have raw := mul_le_mul_right (unit s)
    (Common.mul_le_mul (mul_le_mul_left two (Common.mul_le_mul small small)) onePlus)
  have power : Γ ⊢[PRAAx] (two*(U*U)*(two*U))*unit s ≐ unit (num 3*h+(s+two)) := by
    have e : Γ ⊢[PRAAx] (two*(U*U)*(two*U))*unit s ≐ (U*U*U)*(unit s*num 4) := by ipra_ring
    have cubed : Γ ⊢[PRAAx] U*U*U ≐ unit (num 3*h) :=
      (congrMul (pw_add two h h).eqSymm (.eqRefl _)).eqTrans ((pw_add two (h+h) h).eqSymm.eqTrans
        (congrAp2 powF (by ipra_ring) (.eqRefl _)))
    exact e.eqTrans ((congrMul cubed ((congrMul (.eqRefl _) (pw_numeral 2 2).eqSymm).eqTrans
      (pw_add two s two).eqSymm)).eqTrans (pw_add two (num 3*h) (s+two)).eqSymm)
  have budget : Γ ⊢[PRAAx] le (num 3*h+(s+two)) (stepExponent r q J b) := by
    ipra_le! with [height_large r q J b] using [s, logPrecision, stepExponent, height, halfHeight, h]
  exact le_trans raw (le_congr power.eqSymm (.eqRefl _) (unit_monotone budget))

theorem mesh_pays_chart (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (stepCost q J*unit (logPrecision r)) (stepDen r q J b) := by
  let h := height r q J b
  let C := stepCost q J
  let s := logPrecision r
  have hC : Γ ⊢[PRAAx] le (binaryLength C) h := by
    dsimp only [C, h, height, halfHeight]
    ipra_le!
  have cap := le_trans (binary_length_correct C).andE₁ (unit_monotone hC)
  have hs : Γ ⊢[PRAAx] le s h := by ipra_le! with [height_large r q J b] using [s, logPrecision, h, height, halfHeight]
  have both := Common.mul_le_mul cap (unit_monotone hs)
  exact le_trans (le_congr (.eqRefl _) (pw_add two h h).eqSymm both)
    (unit_monotone (by ipra_le! using [stepExponent, h, height, halfHeight]))

theorem clocks_pays_prefix (r q J b p : PTm n)
    (hp : Γ ⊢[PRAAx] le (precisionFloor r q J b) p) :
    Γ ⊢[PRAAx] le ((stepDen r q J b*rowCost (cutoff r q J b) (cutoffBits r q J b))*unit (logPrecision r)) (unit p) := by
  let C := stepDen r q J b*rowCost (cutoff r q J b) (cutoffBits r q J b)
  let s := logPrecision r
  exact le_trans (le_congr (mul_comm (unit s) C) (pw_add two s (binaryLength C)).eqSymm
    (mul_le_mul_left (unit s) (binary_length_correct C).andE₁)) (unit_monotone hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedDerivativeClock
