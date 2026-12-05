import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRealChart
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogPrefixAgreement

/-! Independent dyadic clocks for comparing a retained derivative with
a first logarithmic Dirichlet moment at a fixed strict-right argument. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedDerivativeClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderRetainedRealChart (stepCost)
open RawCharacterFractionalLogName (tailIndex)
open RawCharacterFractionalLogTail (stage)
open RawCharacterFractionalLogWeight (stride)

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
  let t := tailIndex (logPrecision r) one b
  have e : Γ ⊢[PRAAx] (two*(two*unit R))*unit s ≐ unit ((s+R)+two) := by
    have a : Γ ⊢[PRAAx] (two*(two*unit R))*unit s ≐ (unit s*unit R)*num 4 := by ipra_ring
    exact a.eqTrans ((congrMul (pw_add two s R).eqSymm (pw_numeral 2 2).eqSymm).eqTrans
      (pw_add two (s+R) two).eqSymm)
  have room : Γ ⊢[PRAAx] le ((s+R)+two) (shell r q J b) :=
    le_congr (.eqRefl _) (by dsimp only [s,R,t,shell,tailOffset,valuePrecision]; ipra_ring)
      (le_add_right ((s+R)+two) t)
  exact le_congr e.eqSymm (.eqRefl _) (unit_monotone room)

private theorem height_large (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (r+num 6) (height r q J b) := by
  let H := halfHeight r q J b
  have h : Γ ⊢[PRAAx] le (r+num 6) H :=
    le_of_eq_add (d := binaryLength (rate b*(num 8+tailOffset r b))+binaryLength (stepCost q J))
      (by unfold H halfHeight; ipra_ring)
  exact le_trans h (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H Common.one_le_two))

private theorem cutoff_height_paid (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (cutoffBits r q J b) (unit (height r q J b)) := by
  let R := rate b
  let L := tailOffset r b
  let H := halfHeight r q J b
  let X := R*(num 8+L)
  let U := unit H
  let B := cutoffBits r q J b
  have hH : Γ ⊢[PRAAx] le one H := le_trans (Common.one_le_succ (num 5))
    (le_trans (le_add_left (num 6) r) (le_of_eq_add (d := binaryLength X+binaryLength (stepCost q J))
      (by unfold H halfHeight X R L; ipra_ring)))
  have hu : Γ ⊢[PRAAx] le H U := le_trans (le_succ_self H) (RationalClosure.succ_le_two_pow H)
  have hw : Γ ⊢[PRAAx] le (binaryLength X) H :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have hX := le_trans (binary_length_correct (Γ := Γ) X).andE₁ (unit_monotone hw)
  have paid : Γ ⊢[PRAAx] le B (X*H) := by
    have half : Γ ⊢[PRAAx] le L (L*H) := le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hH)
    exact le_congr (by unfold B cutoffBits shell stepExponent height; dsimp only [R,L,H]; ipra_ring)
      (by dsimp only [X]; ipra_ring) (mul_le_mul_right R (add_le_add_left (num 8*H) half))
  exact le_trans paid (le_congr (.eqRefl _) ((pw_add two H H).eqSymm.eqTrans
    (congrAp2 powF (by unfold height; dsimp only [H]; ipra_ring) (.eqRefl _))) (Common.mul_le_mul hX hu))

theorem cutoff_bits_le_step (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (cutoffBits r q J b) (stepDen r q J b) :=
  le_trans (cutoff_height_paid r q J b)
    (unit_monotone (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ (num 3)))))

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
  have onePlus : Γ ⊢[PRAAx] le (one+B) (two*U) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add (unit_positive h) small)
  have raw := mul_le_mul_right (unit s)
    (Common.mul_le_mul (mul_le_mul_left two (Common.mul_le_mul small small)) onePlus)
  have power : Γ ⊢[PRAAx] (two*(U*U)*(two*U))*unit s ≐ unit (num 3*h+(s+two)) := by
    have e : Γ ⊢[PRAAx] (two*(U*U)*(two*U))*unit s ≐ (U*U*U)*(unit s*num 4) := by ipra_ring
    have cubed : Γ ⊢[PRAAx] U*U*U ≐ unit (num 3*h) :=
      (congrMul (pw_add two h h).eqSymm (.eqRefl _)).eqTrans ((pw_add two (h+h) h).eqSymm.eqTrans
        (congrAp2 powF (by ipra_ring) (.eqRefl _)))
    exact e.eqTrans ((congrMul cubed ((congrMul (.eqRefl _) (pw_numeral 2 2).eqSymm).eqTrans
      (pw_add two s two).eqSymm)).eqTrans (pw_add two (num 3*h) (s+two)).eqSymm)
  have budget : Γ ⊢[PRAAx] le (num 3*h+(s+two)) (stepExponent r q J b) :=
    le_congr (by unfold s logPrecision; ipra_ring) (by unfold stepExponent; dsimp only [h]; ipra_ring)
      (add_le_add_left (num 3*h) (height_large r q J b))
  exact le_trans raw (le_congr power.eqSymm (.eqRefl _) (unit_monotone budget))

theorem mesh_pays_chart (r q J b : PTm n) :
    Γ ⊢[PRAAx] le (stepCost q J*unit (logPrecision r)) (stepDen r q J b) := by
  let h := height r q J b
  let H := halfHeight r q J b
  let C := stepCost q J
  let s := logPrecision r
  have hC : Γ ⊢[PRAAx] le (binaryLength C) h := le_trans
    (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H Common.one_le_two))
  have cap := le_trans (binary_length_correct C).andE₁ (unit_monotone hC)
  have hs : Γ ⊢[PRAAx] le s h :=
    le_trans (le_congr (.eqRefl _) (.eqRefl _) (add_le_add_left r (le_trans (le_succ_self (num 4)) (le_succ_self (num 5)))))
      (height_large r q J b)
  have both := Common.mul_le_mul cap (unit_monotone hs)
  exact le_trans (le_congr (.eqRefl _) (pw_add two h h).eqSymm both)
    (unit_monotone (le_of_eq_add (d := two*h) (by unfold stepExponent; dsimp only [h]; ipra_ring)))

theorem clocks_pays_prefix (r q J b p : PTm n)
    (hp : Γ ⊢[PRAAx] le (precisionFloor r q J b) p) :
    Γ ⊢[PRAAx] le ((stepDen r q J b*rowCost (cutoff r q J b) (cutoffBits r q J b))*unit (logPrecision r)) (unit p) := by
  let C := stepDen r q J b*rowCost (cutoff r q J b) (cutoffBits r q J b)
  let s := logPrecision r
  exact le_trans (le_congr (mul_comm (unit s) C) (pw_add two s (binaryLength C)).eqSymm
    (mul_le_mul_left (unit s) (binary_length_correct C).andE₁)) (unit_monotone hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedDerivativeClock
