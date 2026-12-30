import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelSamples
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeSample

/-! # Translated values covered by paired samples

For each translated value choose a sample and a complex value
of at most that sample's magnitude. This permits a change of phase.
Accuracy of half the tolerance gives the factor of two used in
the kernel comparison at any significant paired maximum. -/

set_option autoImplicit false
set_option maxHeartbeats 1960000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalMetric (distanceBounded squaredTolerance qnormSq
  subst_distanceBounded subst_squaredTolerance subst_qnormSq)
open GaussianRationalRelativeNormAlgebra (relative twice_of_nearby comparisons
  comparisonPieces subst_comparisonPieces)
open RationalArgmin (rationalLE transitive subst_rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {Y m i j B T v w N M x S L : PTm n} {P A D C g t I V : PTm 2}

def nearbySample (Y m j i v w B T : PTm n) :=
  lt i m ⋏ rationalLE (qnormSq v) (qnormSq (pairedValue Y i j)) ⋏
    distanceBounded w v B (two*T)

ipra_subst nearbySample [subst_rationalLE,subst_qnormSq,subst_pairedValue,
  subst_distanceBounded,PTm.subst_mul,InductTactics.subst_two]

theorem relative_of_sample (ht : Γ ⊢[PRAAx] le one T)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T)
      (qnormSq (pairedValue Y (pairedPeak Y m j) j)))
    (h : Γ ⊢[PRAAx] nearbySample Y m j i v w B T) :
    Γ ⊢[PRAAx] relative w two one (pairedValue Y (pairedPeak Y m j) j) :=
  twice_of_nearby ht hy (transitive h.andE₂.andE₁ (paired_peak_bound Y j h.andE₁)) h.andE₂.andE₂

def coveredPieces (P A D C g I V : PTm 2) (M x L Y m j B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let atIndex := fun f => inst2 f (var 0) (Syn.shift x)
    nearbySample (Syn.shift Y) (Syn.shift m) (Syn.shift j)
      (atIndex I) (atIndex V) (atIndex P) (Syn.shift B) (Syn.shift T) ⋏
    distanceBounded (atIndex A) (atIndex C) (two * atIndex g) (Syn.shift L) ⋏
    distanceBounded (atIndex D) (atIndex C) (two * atIndex g) (Syn.shift L))

def coveredSums (P A D C g t I V : PTm 2) (N M x L S Y m j B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let z := inst2 t (var 0) (Syn.shift x)
    coveredPieces P A D C g I V (Syn.shift M) z (Syn.shift L) (Syn.shift Y)
      (Syn.shift m) (Syn.shift j) (Syn.shift B) (Syn.shift T) ⋏
    le (ap2 (sumF g) (Syn.shift M) z) (Syn.shift S))

ipra_subst coveredPieces [Syn.shift_subst,Syn.subst_shift,subst_nearbySample,
  subst_inst2,subst_distanceBounded,PTm.subst_mul,InductTactics.subst_two]
ipra_subst coveredSums [Syn.shift_subst,Syn.subst_shift,subst_coveredPieces,
  subst_inst2,subst_le,subst_ap2]

theorem pieces_of_cover (ht : Γ ⊢[PRAAx] le one T)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T)
      (qnormSq (pairedValue Y (pairedPeak Y m j) j)))
    (h : Γ ⊢[PRAAx] coveredPieces P A D C g I V M x L Y m j B T) :
    Γ ⊢[PRAAx] comparisonPieces P A D C g M x L (pairedValue Y (pairedPeak Y m j) j) := by
  unfold comparisonPieces
  ipra_enter [hi] with [ht,hy] using [subst_pairedPeak,subst_pairedValue,subst_rationalLE,
    subst_qnormSq,subst_squaredTolerance]
  have row := h.allOpen.wk.impE hi
  exact .andI (relative_of_sample ht hy row.andE₁) row.andE₂

theorem comparisons_of_cover (ht : Γ ⊢[PRAAx] le one T)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T)
      (qnormSq (pairedValue Y (pairedPeak Y m j) j)))
    (h : Γ ⊢[PRAAx] coveredSums P A D C g t I V N M x L S Y m j B T) :
    Γ ⊢[PRAAx] comparisons P A D C g t N M x L (pairedValue Y (pairedPeak Y m j) j) S := by
  unfold comparisons
  ipra_enter [hi] with [ht,hy] using [subst_pairedPeak,subst_pairedValue,subst_rationalLE,
    subst_qnormSq,subst_squaredTolerance,subst_comparisonPieces,subst_ap2,subst_inst2]
  have row := h.allOpen.wk.impE hi
  exact .andI (pieces_of_cover ht hy row.andE₁) row.andE₂

#print axioms relative_of_sample
#print axioms pieces_of_cover
#print axioms comparisons_of_cover

end LeanProofs.IPRA.Analysis.RationalColumnPeak
