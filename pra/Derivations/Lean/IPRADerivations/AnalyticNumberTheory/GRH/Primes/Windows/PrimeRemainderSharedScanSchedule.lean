import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMeshChargePayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalScaledMeshPrime

/-! One original coarse scan supplies the prime and both stored
charges at the fixed fine chart denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedScanSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderMeshChargePayment (chargeFloor chargeTarget)
open PrimeRemainderObservationSchedule (scanHorizon)
open PrimeRemainderRationalEntrySchedule (coarseFloor entryPrecision)
open PrimeRemainderZerothGridSchedule (cutoffExponent horizonRatio literal_cutoffs)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

/-- The independent cutoff demand may include any named Euler or
chart prerequisites. W is a bound on the chosen center observation. -/
def sharedTarget (A W D demand : PTm n) : PTm n := chargeTarget A W D+demand

def chartPrimePrecision (A D : PTm n) : PTm n := succ (binaryLength D)+binaryLength A

def sharedRatio (A W D demand : PTm n) : PTm n :=
  horizonRatio A (succ (chartPrimePrecision A D)) (sharedTarget A W D demand)

def sharedCoarseFloor (A Q K W demand : PTm n) : PTm n :=
  let D := pw Q (succ K)
  let w := chartPrimePrecision A D
  let R := sharedRatio A W D demand
  let C := unit (cutoffExponent A R)
  let e := entryPrecision (succ w) C
  coarseFloor A Q K (succ R) e+chargeFloor A D K

/-- Literal scan input, computed from the fine denominator, the
original grid order and the two independently supplied demands. -/
def ratioProgram (grid : Grid) (Q W demand : PTm 1) : PTm 1 :=
  sharedRatio (pw grid.scale (num 3)) W (pw Q (succ grid.order)) demand

def sharedHorizon (grid : Grid) (Q W demand : PTm 1) : PTm 1 :=
  scanHorizon grid (ratioProgram grid Q W demand)

private theorem subst_horizonRatio (σ : Fin n → PTm m) (A r target : PTm n) :
    Syn.subst σ (horizonRatio A r target) =
      horizonRatio (Syn.subst σ A) (Syn.subst σ r) (Syn.subst σ target) := by
  let a := Syn.subst σ A
  let p := Syn.subst σ r
  let t := Syn.subst σ target
  change Syn.subst σ (two*(r+binaryLength (num 40*succ A)+binaryLength target)) =
    two*(p+binaryLength (num 40*succ a)+binaryLength t)
  simp only [a,p,t,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,PTm.subst_num,subst_binaryLength]

private theorem ratio_at (grid : Grid) (Q W demand : PTm 1) (x : PTm n) :
    scalarAt (ratioProgram grid Q W demand) x =
      sharedRatio (pw (scalarAt grid.scale x) (num 3)) (scalarAt W x)
        (pw (scalarAt Q x) (succ (scalarAt grid.order x))) (scalarAt demand x) := by
  simp only [ratioProgram,scalarAt,sharedRatio,subst_horizonRatio,chartPrimePrecision,
    sharedTarget,chargeTarget,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_num,
    subst_binaryLength,subst_ap2,pw]

/-- The same upper floor makes both earlier precision calculations
valid on a later coarse denominator. -/
theorem shared_coarse_payments (A Q K W demand S : PTm n)
    (hS : Γ ⊢[PRAAx] le (sharedCoarseFloor A Q K W demand) S) :
    let D := pw Q (succ K)
    let w := chartPrimePrecision A D
    let R := sharedRatio A W D demand
    let C := unit (cutoffExponent A R)
    let e := entryPrecision (succ w) C
    Γ ⊢[PRAAx] le (coarseFloor A Q K (succ R) e) S ⋏ le (chargeFloor A D K) S := by
  intro D w R C e
  exact .andI (le_trans (le_add_right _ _) hS) (le_trans (le_add_left _ _) hS)

/-- The actual shared literal positive prefix reaches the cutoff
demand, retains the same full cutoff cap as the prime schedule, and
keeps the horizon between its two coarse multiples. -/
theorem shared_scan_payments (grid : Grid) (Q W demand : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x)) :
    let A := pw (scalarAt grid.scale x) (num 3)
    let S := scalarAt grid.denominator x
    let D := pw (scalarAt Q x) (succ (scalarAt grid.order x))
    let p := scalarAt demand x
    let M := scalarAt W x
    let target := sharedTarget A M D p
    let R := sharedRatio A M D p
    let H := sharedHorizon grid Q W demand
    let X := scalarAt (lastCutoff grid (pred H)) x
    let F := scalarAt (lastCutoff grid H) x
    Γ ⊢[PRAAx] le (chargeTarget A M D) target ⋏ le p X ⋏ le X F ⋏
      le F (unit (cutoffExponent A R)) ⋏ le one F ⋏ le one (scalarAt H x) ⋏
      le (S*R) (scalarAt H x) ⋏ le (scalarAt H x) (S*succ R) := by
  intro A S D p M target R H X F
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le ha (num 3)
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hQ _
  have read : scalarAt (ratioProgram grid Q W demand) x = R := ratio_at grid Q W demand x
  have ready : Γ ⊢[PRAAx] le (binaryLength target) (scalarAt (ratioProgram grid Q W demand) x) := by
    rw [read]
    let j := chartPrimePrecision A D
    let d := num 40*succ A
    let t := binaryLength target
    let B := succ j+binaryLength d+t
    change Γ ⊢[PRAAx] le t (two*B)
    have sub : Γ ⊢[PRAAx] le t B := le_add_left _ _
    have double : Γ ⊢[PRAAx] le B (two*B) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right B Common.one_le_two)
    exact le_trans sub double
  have window := literal_cutoffs grid (ratioProgram grid Q W demand) x ha hS target ready
  have lower : Γ ⊢[PRAAx] le (S*R) (scalarAt H x) := read ▸ window.andE₂.andE₂.andE₂.andE₂
  have bound : Γ ⊢[PRAAx] le F (unit (cutoffExponent A R)) := read ▸ window.andE₂.andE₂.andE₁
  have active : Γ ⊢[PRAAx] le X F := window.andE₂.andE₁
  have charge : Γ ⊢[PRAAx] le (chargeTarget A M D) target := le_add_right _ _
  have need : Γ ⊢[PRAAx] le p X := le_trans (le_add_left _ _) window.andE₁
  have positive : Γ ⊢[PRAAx] le one (chargeTarget A M D) := by
    change Γ ⊢[PRAAx] le one (M*A*D+num 4*A*A*D)
    exact le_trans (positive_product _ _ (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 3)) hA) hA) hD) (le_add_left _ _)
  have fullPositive : Γ ⊢[PRAAx] le one F := le_trans positive (le_trans charge (le_trans window.andE₁ active))
  have shape : scalarAt H x = succ (S*R) := by
    change scalarAt (scanHorizon grid (ratioProgram grid Q W demand)) x = _
    have eq : scalarAt (scanHorizon grid (ratioProgram grid Q W demand)) x =
        succ (S*scalarAt (ratioProgram grid Q W demand) x) := by
      simp only [scanHorizon,scalarAt,S,PTm.subst_succ,PTm.subst_mul]
    rw [eq,read]
  have upper : Γ ⊢[PRAAx] le (scalarAt H x) (S*succ R) := by
    rw [shape]
    exact le_congr (succ_eq_add_one _).eqSymm (mul_succ S R).eqSymm (add_le_add_left (S*R) hS)
  exact .andI charge (.andI need (.andI active (.andI bound (.andI fullPositive
    (.andI window.andE₂.andE₂.andE₂.andE₁ (.andI lower upper))))))

/-- The shared scan covers at least two original coarse steps,
as required by the central window mass estimate. -/
theorem shared_scan_covers_two_steps (grid : Grid) (Q W demand : PTm 1) (x : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x)) :
    let S := scalarAt grid.denominator x
    Γ ⊢[PRAAx] le (S+S) (scalarAt (sharedHorizon grid Q W demand) x) := by
  intro S
  let A := pw (scalarAt grid.scale x) (num 3)
  let D := pw (scalarAt Q x) (succ (scalarAt grid.order x))
  let M := scalarAt W x
  let p := scalarAt demand x
  let R := sharedRatio A M D p
  let X := sharedTarget A M D p
  let w := chartPrimePrecision A D
  have base : Γ ⊢[PRAAx] le one (succ w+binaryLength (num 40*succ A)+binaryLength X) :=
    le_trans (Common.one_le_succ w) (le_trans (le_add_right _ _) (le_add_right _ _))
  have twoSteps : Γ ⊢[PRAAx] le two R :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two base)
  have scan := shared_scan_payments grid Q W demand x ha hS hQ
  have endLower : Γ ⊢[PRAAx] le (S*R) (scalarAt (sharedHorizon grid Q W demand) x) :=
    scan.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left S twoSteps)) endLower

/-- The dyadic precision selected before the scan gives the actual
fine chart denominator at the displayed order. -/
theorem distance_at_chart_denominator (Q K u v E : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let D := pw Q (succ K)
    (Γ ⊢[PRAAx] distanceBounded u v E (unit (binaryLength D))) →
    (Γ ⊢[PRAAx] distanceBounded u v E D) := by
  intro D h
  exact distance_radius_mono_den (pw_one_le hQ _) (binary_length_correct D).andE₁ h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSharedScanSchedule
