import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedCover
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianMidpointDistance

/-! # Comparing two weights directly at each translated sample

Use the midpoint of the two actual weights as the common comparison.
Only their difference has to be controlled at each point of the cover. -/

set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalRelativeNormAlgebra (midpoint subst_midpoint midpoint_left midpoint_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {Y m j B T N M x S L : PTm n} {P A D g t I V : PTm 2}

def directPieces (P A D g I V : PTm 2) (M x L Y m j B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    let atIndex := fun f => inst2 f (var 0) (Syn.shift x)
    nearbySample (Syn.shift Y) (Syn.shift m) (Syn.shift j)
      (atIndex I) (atIndex V) (atIndex P) (Syn.shift B) (Syn.shift T) ⋏
    distanceBounded (atIndex A) (atIndex D) (two * (two * atIndex g)) (Syn.shift L))

def directCover (P A D g t I V : PTm 2) (N M x L S Y m j B T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let z := inst2 t (var 0) (Syn.shift x)
    directPieces P A D g I V (Syn.shift M) z (Syn.shift L) (Syn.shift Y)
      (Syn.shift m) (Syn.shift j) (Syn.shift B) (Syn.shift T) ⋏
    le (ap2 (sumF g) (Syn.shift M) z) (Syn.shift S))

ipra_subst directPieces [Syn.shift_subst,Syn.subst_shift,subst_nearbySample,
  subst_inst2,subst_distanceBounded,PTm.subst_mul,InductTactics.subst_two]
ipra_subst directCover [Syn.shift_subst,Syn.subst_shift,subst_directPieces,
  subst_inst2,subst_le,subst_ap2]

theorem pieces_of_direct (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] directPieces P A D g I V M x L Y m j B T) :
    Γ ⊢[PRAAx] coveredPieces P A D (midpoint A D) g I V M x L Y m j B T := by
  unfold coveredPieces
  ipra_enter [hi] with [hl] using [subst_inst2]
  have row := h.allOpen.wk.impE hi
  refine .andI row.andE₁ ?_
  simp only [inst2,subst_midpoint]
  exact .andI (midpoint_left hl row.andE₂) (midpoint_right hl row.andE₂)

theorem cover_of_direct (hl : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] directCover P A D g t I V N M x L S Y m j B T) :
    Γ ⊢[PRAAx] coveredSums P A D (midpoint A D) g t I V N M x L S Y m j B T := by
  unfold coveredSums
  ipra_enter [hi] with [hl] using [subst_coveredPieces,subst_ap2,subst_inst2]
  have row := h.allOpen.wk.impE hi
  exact .andI (pieces_of_direct hl row.andE₁) row.andE₂

#print axioms pieces_of_direct
#print axioms cover_of_direct

end LeanProofs.IPRA.Analysis.RationalColumnPeak
