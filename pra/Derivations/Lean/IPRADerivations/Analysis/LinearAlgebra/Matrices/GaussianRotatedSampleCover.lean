import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedComparison
import IPRADerivations.Core.SpecializeTactic

/-! # Carry a cover of uncorrected sums to the exponential matrix

Keep the selected indices, weights and error budget. The only
change is the explicit formula for the comparison values. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalOrbitRows (orbit_entry_unit)
open GaussianBalancedRadiusSyntax (unit)
open GaussianMinorProjection (fits)
open GaussianRationalConjugation (point_congr)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalOrbitMoments (circleRows tag gridData sample)
open GaussianRationalPowerAlgebra (unit_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalColumnPeak (directCover directPieces nearbySample)

variable {n : ℕ} {Γ : List (Fm PTm n)} {I V A D g : PTm 2}
  {M L S Y m j B T : PTm n}

theorem sample_comparison (d : Data) (i a x K N k l : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x)
    (ht : Γ ⊢[PRAAx] le one T) (ha : Γ ⊢[PRAAx] lt a (unit (succ k))) :
    let y := inst2 tag a (gridData (degreeSum d x) (width d x) K N x k l)
    (Γ ⊢[PRAAx] nearbySample Y m j (inst2 I i y) (inst2 V i y) (inst2 (rawSample d) i y) B T) →
    (Γ ⊢[PRAAx] nearbySample Y m j (inst2 I i y) (inst2 (reflected d V) i y)
      (inst2 (sample (familyCode d)) i y) B T) := by
  intro y near
  have hz := (orbit_entry_unit (rotation k l) _ a ha (rotation_unit k l)).andE₂
  have e := raw_sample_at (Γ := Γ) d (degreeSum d x) (width d x) i a x K N k l
  exact reflect_comparison (unit_power _ _ hz) ht (reflected_at d V _ _ _ _ _ _ _ _ _)
    ((rotated_sample d i a x K N k l h ha).eqTrans
      (qmul_congr (.eqRefl _) (point_congr e.eqSymm))) near

theorem rotated_cover (d : Data) (x K N k l : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x)
    (ht : Γ ⊢[PRAAx] le one T) :
    let s := gridData (degreeSum d x) (width d x) K N x k l
    (Γ ⊢[PRAAx] directCover (rawSample d) A D g tag I V (unit (succ k)) M s L S Y m j B T) →
    (Γ ⊢[PRAAx] directCover (sample (familyCode d)) A D g tag I (reflected d V)
      (unit (succ k)) M s L S Y m j B T) := by
  intro s rows
  unfold s at rows ⊢
  unfold directCover
  ipra_enter [ha] with [h,ht,rows]
  ipra_scope a sh Δ
  ipra_specialize rows at a as row with [ha] using [directCover]
  refine .andI ?_ row.andE₂
  have pieces := row.andE₁
  unfold directPieces
  ipra_enter [hi] with [h,ht,ha,pieces]
  ipra_scope i sh' Δ'
  ipra_specialize pieces at i as cell with [hi] using [directPieces]
  exact .andI (sample_comparison d i (sh' a) (sh' (sh x)) (sh' (sh K)) (sh' (sh N))
    (sh' (sh k)) (sh' (sh l)) h ht ha cell.andE₁) cell.andE₂

#print axioms sample_comparison
#print axioms rotated_cover

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
