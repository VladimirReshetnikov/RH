import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRadial

/-! Errors for the original, ungauged pair of Fourier modes on the native product clock. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNative

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameBounds (U sample_bound)
open GaussianNameArithmetic (multiplyModulus multiplyData multiply_fast product_distance addData add_fast sum_distance)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiSummand (sample)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityWaves (modeF pairF mode_name)
open TerminalVacuumJacobiSigmaParityRadial (cap)
open TerminalVacuumJacobiSigmaParityRaw (raw cost)
open TerminalVacuumJacobiSigmaParityBlock (blockF)
open private sample_bounded from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowBound

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nativePair (N d : PTm n) (a b r s x y : ZT n) :=
  multiplyData modeF modeF (raw N d a b x) (raw N d r s y)

def loss (N d : PTm n) (a b r s x y : ZT n) :=
  let u := raw N d a b x
  let v := raw N d r s y
  (multiplyModulus modeF modeF u v+one)+(cost N d a b x*U modeF v+cap*cost N d r s y)

theorem pair_name (N d : PTm n) (a b r s x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN pairF (nativePair N d a b r s x y) :=
  multiply_fast _ _ _ _ (mode_name _ _ _ _ hN hd) (mode_name _ _ _ _ hN hd)

theorem pair_error (N d p q k j : PTm n) (a b r s x y : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] distanceBounded (ap2 pairF j (nativePair N d a b r s x y))
      (qmul (sample p q N (numerator d k) (denominator k) a b x)
        (sample p q N (numerator d k) (denominator k) r s y))
      (loss N d a b r s x y) (unit j) := by
  have u : Γ ⊢[PRAAx] pointCN modeF (raw N d a b x) := mode_name _ _ _ _ hN hd
  have v : Γ ⊢[PRAAx] pointCN modeF (raw N d r s y) := mode_name _ _ _ _ hN hd
  have hU := unit_positive (Γ := Γ) j
  have left := TerminalVacuumJacobiSigmaParityRaw.read N d p q k j a b x hN hd hp hq hk
  have right := TerminalVacuumJacobiSigmaParityRaw.read N d p q k j r s y hN hd hp hq hk
  have cmp := product_distance _ _ _ _ _ _ _ _ _ hU left right (sample_bound modeF _ j v)
    (sample_bounded p q N (numerator d k) _ a b x hN (coefficient_range d k hd).andE₁)
  exact distance_triangle_same _ _ _ _ _ _ hU (multiply_sample_error _ _ _ _ j u v) cmp

#print axioms pair_name
#print axioms pair_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNative
