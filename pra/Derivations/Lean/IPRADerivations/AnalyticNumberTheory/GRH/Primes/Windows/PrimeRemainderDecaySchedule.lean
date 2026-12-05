import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDecayGlobalBound

/-! Choose precision and grid floors for the uniform signed entry-radius. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDecaySchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum)
open RawCharacterFractionalLogWeight (stride)
open PrimeRemainderGeometricHinge (arithmeticCoefficient lastCutoff primeHinge)
open PrimeRemainderObservedEntryFold (Observation cutoffClocks geometricBody negativeBody)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderEntryFold (weightedBody)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cleared coefficient of the negative-entry error after normalizing
by the harmonic and cutoff factorial denominators. -/
def negativeCost (b k : PTm n) : PTm n :=
  let s := stride k b
  b*(num 16*unit s*pw (s+two) k+num 8)

/-- Reserve the requested inverse precision on top of another grid floor. -/
def denominatorFloor (S₀ T b k : PTm n) : PTm n :=
  succ (S₀+T*negativeCost b k)

theorem denominator_floor (S₀ T b k : PTm n) :
    Γ ⊢[PRAAx] le S₀ (denominatorFloor S₀ T b k) ⋏
      le (T*negativeCost b k) (succ (denominatorFloor S₀ T b k)) := by
  exact .andI
    (le_trans (le_add_right S₀ (T*negativeCost b k)) (le_succ_self _))
    (le_trans (le_add_left (T*negativeCost b k) S₀)
      (le_trans (le_succ_self _) (le_succ_self _)))

/-- The same root clock can pay both the original observation and the
cutoff-wide contribution of its one-unit rounding error. -/
def weightClockFloor (N k P : PTm n) : PTm n :=
  binaryLength (P*N+N*pw (binaryLength N+two) k)

theorem weight_clock_floor (N k P K : PTm n)
    (hK : Γ ⊢[PRAAx] le (weightClockFloor N k P) K) :
    Γ ⊢[PRAAx] le (P*N) (unit K) ⋏ le (N*pw (binaryLength N+two) k) (unit K) := by
  have total := le_trans (binary_length_correct (P*N+N*pw (binaryLength N+two) k)).andE₁
    (pw_le_pw_exp (le_succ_self one) hK)
  exact .andI (le_trans (le_add_right _ _) total) (le_trans (le_add_left _ _) total)

/-- Pay the complete negative fold at any desired inverse precision on
its original harmonic normalization. -/
theorem negative_fold_at_precision (data : Observation) (smoothing : SmoothingData) (T x : PTm n)
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hHorizon : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x)
    (hK : Γ ⊢[PRAAx] le (weightClockFloor (scalarAt smoothing.cutoff x) (scalarAt data.order x)
      (scalarAt data.tolerance x)) (scalarAt data.weightClock x))
    (hT : Γ ⊢[PRAAx] le one T)
    (hPay : Γ ⊢[PRAAx] le
      (T*negativeCost (pw (scalarAt data.grid.scale x) (num 3)) (scalarAt data.order x))
      (succ (scalarAt data.grid.denominator x))) :
    let N := scalarAt smoothing.cutoff x
    let F := fact (scalarAt smoothing.horizon x)
    let W := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody W (geometricBody data)) (succ N) x)
      (sum (weightedBody W (negativeBody data)) (succ N) x)
      (fact N*F) T := by
  intro N F W
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let k := scalarAt data.order x
  let s := stride k E
  let A := E*fact N*F*(num 16*unit s*pw (s+two) k+num 8)
  let D := succ (scalarAt data.grid.denominator x)
  have round := (weight_clock_floor N k (scalarAt data.tolerance x) (scalarAt data.weightClock x) hK).andE₂
  have radius := PrimeRemainderDecayGlobalBound.negative_fold_uniform_radius data smoothing x
    hMesh hHorizon hClocks round
  have pay := mul_le_mul_left (fact N*F) hPay
  exact distance_radius_mono _ _ A D (fact N*F) T (Common.one_le_succ _) hT
    (le_congr (by unfold A negativeCost; ipra_ring) (.eqRefl _) pay) radius

private theorem dyadic_homogeneous (S r H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le (S*r) H) :
    Γ ⊢[PRAAx] le (unit r*pw S H) (pw (succ S) H) := by
  have Ssucc := Common.pos_of_one_le hS
  have half : Γ ⊢[PRAAx] le (two*pw S S) (pw (succ S) S) := by
    have switch : Γ ⊢[PRAAx] S*pw S (pred S) ≐ pw S S :=
      (mul_comm S _).eqTrans ((pw_succ S (pred S)).eqSymm.eqTrans (congrAp2 powF Ssucc.eqSymm (.eqRefl _)))
    have atPred := pw_bernoulli_unit (Γ := Γ) S (pred S)
    have lo : Γ ⊢[PRAAx] pw S (succ (pred S))+succ (pred S)*pw S (pred S) ≐ two*pw S S :=
      (congrAdd (congrAp2 powF Ssucc.eqSymm (.eqRefl _))
        ((congrMul Ssucc.eqSymm (.eqRefl _)).eqTrans switch)).eqTrans (by ipra_ring)
    exact le_congr lo (congrAp2 powF Ssucc.eqSymm (.eqRefl _)) atPred
  have powHalf : Γ ⊢[PRAAx] le (unit r*pw S (S*r)) (pw (succ S) (S*r)) :=
    le_congr ((pw_mul_bases two (pw S S) r).eqTrans (congrMul (.eqRefl _) (pw_pow S S r)))
      (pw_pow (succ S) S r) (pw_le_pw r half)
  let j := monus H (S*r)
  have split : Γ ⊢[PRAAx] H ≐ S*r+j := eq_add_of_le hH
  have read (a : PTm n) : Γ ⊢[PRAAx] pw a H ≐ pw a (S*r)*pw a j :=
    (congrAp2 powF split (.eqRefl _)).eqTrans (pw_add a (S*r) j)
  have tail := pw_le_pw (Γ := Γ) j (le_succ_self S)
  exact le_congr ((mul_assoc (unit r) _ _).eqTrans (congrMul (.eqRefl _) (read S).eqSymm))
    (read (succ S)).eqSymm (Common.mul_le_mul powHalf tail)

private theorem cutoff_at (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let H := scalarAt horizon x
    scalarAt (lastCutoff grid horizon) x = quo (pw (pw (succ S) E) H) (pw (pw S E) H) := by
  simp only [lastCutoff,primeHinge,scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ]

/-- The original terminal cutoff contains any required dyadic prefix
once the geometric scan has enough rows. With the predecessor horizon
this also applies to the last row actually included in the sum. -/
theorem last_cutoff_ge_dyadic (grid : Grid) (horizon : PTm 1) (r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (scalarAt grid.denominator x*r)
      (pw (scalarAt grid.scale x) (num 3)*scalarAt horizon x)) :
    Γ ⊢[PRAAx] le (unit r) (scalarAt (lastCutoff grid horizon) x) := by
  let S := scalarAt grid.denominator x
  let E := pw (scalarAt grid.scale x) (num 3)
  let N := scalarAt horizon x
  rw [cutoff_at]
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le (pw_one_le (pw_one_le hS E) N))
  exact le_congr ((mul_comm (unit r) _).eqTrans (congrMul (pw_pow S E N).eqSymm (.eqRefl _)))
    (pw_pow (succ S) E N).eqSymm (dyadic_homogeneous S r (E*N) hS hH)

private theorem homogeneous_upper (S r H : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (S*r)) :
    Γ ⊢[PRAAx] le (pw (succ S) H) (pw (num 9) r*pw S H) := by
  have center := SignedGammaGeometricWeights.weight_lower S S S hS
    (le_add_right S S) (le_refl S)
  have cell : Γ ⊢[PRAAx] le (pw (succ S) S) (num 9*pw S S) := by
    unfold SignedGammaGeometricWeights.weight at center
    exact le_congr (.eqRefl _) ((congrMul (.eqRefl _) ((congrAp2 powF (le_refl S)
      (.eqRefl _)).eqTrans (pw_zero (succ S)))).eqTrans (Common.mul_one_right _)) center
  have atFull : Γ ⊢[PRAAx] le (pw (succ S) (S*r)) (pw (num 9) r*pw S (S*r)) :=
    le_congr (pw_pow (succ S) S r)
      ((pw_mul_bases (num 9) (pw S S) r).eqTrans (congrMul (.eqRefl _) (pw_pow S S r)))
      (pw_le_pw r cell)
  let v := monus (S*r) H
  have hSplit : Γ ⊢[PRAAx] S*r ≐ H+v := eq_add_of_le hH
  have read (a : PTm n) : Γ ⊢[PRAAx] pw a (S*r) ≐ pw a H*pw a v :=
    (congrAp2 powF hSplit (.eqRefl _)).eqTrans (pw_add a H v)
  have numBound : Γ ⊢[PRAAx] le (pw (succ S) H*pw S v) (pw (succ S) (S*r)) :=
    le_congr (.eqRefl _) (read (succ S)).eqSymm
      (mul_le_mul_left (pw (succ S) H) (pw_le_pw v (le_succ_self S)))
  have bound := le_trans numBound (le_congr (.eqRefl _) (congrMul (.eqRefl _) (read S)) atFull)
  refine mul_le_cancel_at (Common.pos_of_one_le (pw_one_le hS v)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring) bound

/-- The actual geometric cutoff has a denominator-independent upper bound
at any fixed multiple of the grid denominator. -/
theorem last_cutoff_le_power (grid : Grid) (horizon : PTm 1) (r x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hH : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)*scalarAt horizon x)
      (scalarAt grid.denominator x*r)) :
    Γ ⊢[PRAAx] le (scalarAt (lastCutoff grid horizon) x) (pw (num 9) r) := by
  let S := scalarAt grid.denominator x
  let E := pw (scalarAt grid.scale x) (num 3)
  let H := scalarAt horizon x
  let a := pw (pw S E) H
  let b := pw (pw (succ S) E) H
  rw [cutoff_at]
  change Γ ⊢[PRAAx] le (quo b a) (pw (num 9) r)
  have hPos := Common.pos_of_one_le (pw_one_le (pw_one_le hS E) H)
  have main : Γ ⊢[PRAAx] le b (a*pw (num 9) r) :=
    le_congr (pw_pow (succ S) E H).eqSymm
      ((congrMul (.eqRefl _) (pw_pow S E H).eqSymm).eqTrans (mul_comm _ _))
      (homogeneous_upper S r (E*H) hS hH)
  refine mul_le_cancel_at hPos ?_
  exact le_trans (Division.mul_quo_le hPos) main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDecaySchedule
