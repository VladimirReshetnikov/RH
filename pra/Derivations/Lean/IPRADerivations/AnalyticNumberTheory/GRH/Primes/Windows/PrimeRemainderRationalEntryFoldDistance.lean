import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryDistance
import IPRADerivations.Core.BinderTactics

/-! The original integer cutoff preserves the entry perturbation estimate
when both rational bases approximate the same physical sample. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryFoldDistance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open PrimeRemainderGeometricHinge (crossing crossing_le packed_horizon_at)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalColumnSuffix (columnCoefficient)
open PrimeRemainderRationalEntryDistance (original_entry_value_distance)
open PrimeRemainderRationalFold
  (entryBody entryValue subst_entryValue subst_terminalCost terminalCost terminalCostBody)
open PrimeRemainderRationalHinge (originalHinge)
open SignedGammaGeometricAmplitudeBound (sourceBound subst_sourceBound)
open SignedGammaSignedSampleJet (source_bound_from_sum)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem entry_row_distance (grid : Grid) (horizon U V W Z : PTm 1) (data : SmoothingData)
    (x i B D E H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) (hZ : Γ ⊢[PRAAx] le one (scalarAt Z x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x)) (hwz : Γ ⊢[PRAAx] lt (scalarAt W x) (scalarAt Z x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x) (succ B*monus (scalarAt V x) (scalarAt U x)))
    (gap' : Γ ⊢[PRAAx] le (scalarAt Z x) (succ D*monus (scalarAt Z x) (scalarAt W x)))
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt U x) (scalarAt V x))
      (radiusPoint (scalarAt W x) (scalarAt Z x)) E H) :
    let A := inst2 (terminalCostBody grid horizon data) i x
    let N := scalarAt horizon x
    let F := E*succ B+succ B*succ D*E
    Γ ⊢[PRAAx] distanceBounded (inst2 (entryBody grid horizon U V data) i x)
      (inst2 (entryBody grid horizon W Z data) i x) (A*(N*E+F)) H := by
  intro A N F
  let p := pairT i x
  let h := originalHinge grid horizon data
  let j := crossing h p
  let C := columnCoefficient true grid horizon data p
  let M := columnCoefficient false grid horizon data p
  have at_pair (f : PTm 1) : Γ ⊢[PRAAx] scalarAt f x ≐ scalarAt f (sndT p) :=
    Prf.eqCongr f (fun _ => (snd_pair i x).eqSymm)
  have u := at_pair U
  have v := at_pair V
  have w := at_pair W
  have z := at_pair Z
  have hg := le_congr v (congrMul (.eqRefl _) (congrMonus v u)) gap
  have hg' := le_congr z (congrMul (.eqRefl _) (congrMonus z w)) gap'
  have obs := GaussianRationalDistanceOrder.distance_congr (radius_congr u v) (radius_congr w z)
    (.eqRefl E) (.eqRefl H) near
  have rows := original_entry_value_distance grid horizon U V W Z data p B D E H hH
    (le_congr (.eqRefl _) v hV) (le_congr (.eqRefl _) z hZ) (lt_congr u v huv) (lt_congr w z hwz) hg hg' obs
  have hj : Γ ⊢[PRAAx] le j N := by
    have bound : Γ ⊢[PRAAx] le j (scalarAt horizon (sndT p)) :=
      (packed_horizon_at grid horizon p) ▸ crossing_le h p
    exact le_congr (.eqRefl j) (at_pair horizon).eqSymm bound
  have each : Γ ⊢[PRAAx] le (C*(j*E)+(F*M+M*(j*E))) ((C+M)*(N*E+F)) := by
    have step := Common.add_le_add (mul_le_mul_left (C+M) (mul_le_mul_right E hj))
      (mul_le_mul_left F (le_add_left M C))
    exact le_congr (by ipra_ring) (by ipra_ring : Γ ⊢[PRAAx] (C+M)*(N*E)+F*(C+M) ≐ (C+M)*(N*E+F)) step
  have total : A = C+M := by
    change Syn.subst ![i,x] (terminalCost grid horizon data (pairT (var 0) (var 1))) = terminalCost grid horizon data p
    simp only [p,subst_terminalCost,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa only [entryBody,inst2,subst_entryValue,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,total]
    using distance_radius_mono_same hH each rows

/-- All exact clipped entry powers and negative rate factors on the
complete original integer prefix obey one observation-clock error. -/
theorem original_entry_fold_distance (grid : Grid) (horizon U V W Z : PTm 1) (data : SmoothingData)
    (x B D E H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) (hZ : Γ ⊢[PRAAx] le one (scalarAt Z x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x)) (hwz : Γ ⊢[PRAAx] lt (scalarAt W x) (scalarAt Z x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x) (succ B*monus (scalarAt V x) (scalarAt U x)))
    (gap' : Γ ⊢[PRAAx] le (scalarAt Z x) (succ D*monus (scalarAt Z x) (scalarAt W x)))
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt U x) (scalarAt V x))
      (radiusPoint (scalarAt W x) (scalarAt Z x)) E H) :
    let K := scalarAt (succ data.cutoff) x
    let C := ap2 (sumF (terminalCostBody grid horizon data)) K x
    let N := scalarAt horizon x
    let F := E*succ B+succ B*succ D*E
    Γ ⊢[PRAAx] distanceBounded (sum (entryBody grid horizon U V data) K x)
      (sum (entryBody grid horizon W Z data) K x) (K*(C*(N*E+F))) H := by
  intro K C N F
  let f := entryBody grid horizon U V data
  let g := entryBody grid horizon W Z data
  let c := terminalCostBody grid horizon data
  have caps := source_bound_from_sum (Γ := Γ) c K x
  have rows : Γ ⊢[PRAAx] termsDistance f g K x x (C*(N*E+F)) H := by
    unfold termsDistance
    ipra_enter [hi] with [hv := hV, hz := hZ, uv := huv, wz := hwz, lower := gap, lower' := gap', obs := near,
      hClock := hH] using [subst_le,subst_lt,subst_scalarAt,subst_distanceBounded,subst_radiusPoint,
        PTm.subst_zero,PTm.subst_succ,PTm.subst_mul,PTm.subst_monus,N,F]
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    let K' := Syn.shift K
    let C' := Syn.shift C
    let Δ := lt i K' :: Γ.map Fm.shift
    have cap' : Δ ⊢[PRAAx] sourceBound c K' y C' := by
      simpa only [Δ,i,K',y,C',c,Syn.shift,Fm.shift,subst_sourceBound] using caps.shift.wk (ψ := lt i K')
    have index : Δ ⊢[PRAAx] lt i K' := hi
    have allow : Δ ⊢[PRAAx] le (inst2 c i y) C' := by
      ipra_elim cap' at i with [index] using [sourceBound]
    have row := entry_row_distance grid horizon U V W Z data y i (Syn.shift B) (Syn.shift D) (Syn.shift E) (Syn.shift H)
      hClock hv hz uv wz lower lower' obs
    exact distance_radius_mono_same hClock (mul_le_mul_right _ allow) row
  exact sum_distance f g K x x (C*(N*E+F)) H hH rows

/-- Independent refinements can be compared at the same observation
of the physical base, with the sum of their individual errors. -/
theorem original_entry_fold_against_common_observation (grid : Grid) (horizon U V W Z : PTm 1) (data : SmoothingData)
    (x B D y E₀ E₁ H : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) (hZ : Γ ⊢[PRAAx] le one (scalarAt Z x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x)) (hwz : Γ ⊢[PRAAx] lt (scalarAt W x) (scalarAt Z x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x) (succ B*monus (scalarAt V x) (scalarAt U x)))
    (gap' : Γ ⊢[PRAAx] le (scalarAt Z x) (succ D*monus (scalarAt Z x) (scalarAt W x)))
    (first : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt U x) (scalarAt V x)) y E₀ H)
    (second : Γ ⊢[PRAAx] distanceBounded (radiusPoint (scalarAt W x) (scalarAt Z x)) y E₁ H) :
    let E := E₀+E₁
    let K := scalarAt (succ data.cutoff) x
    let C := ap2 (sumF (terminalCostBody grid horizon data)) K x
    let N := scalarAt horizon x
    let F := E*succ B+succ B*succ D*E
    Γ ⊢[PRAAx] distanceBounded (sum (entryBody grid horizon U V data) K x)
      (sum (entryBody grid horizon W Z data) K x) (K*(C*(N*E+F))) H :=
  original_entry_fold_distance grid horizon U V W Z data x B D (E₀+E₁) H hH hV hZ huv hwz gap gap'
    (distance_triangle_same _ y _ E₀ E₁ H hH first (distance_symmetric _ _ E₁ H hH second))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntryFoldDistance
