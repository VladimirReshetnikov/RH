import IPRADerivations.Core.ClockedDescent
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassLookup
import IPRADerivations.Foundations.GeneratedModels.FirstCoverEnumeration

/-! # Decoding points from retained rational class entries

A successful comparison checks both masks. In particular, decoding a
retained row gives an isometric point, even when the finite list has
not yet stabilized. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.ClockedDescent (inst1_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Matches entry entry_spec)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {M : PRAModel} {x : M.V} {F : TransportLevel}
variable {E a C U h K c w y i j b : PTm 1}

theorem matched_point
    (hit : Matches M x (pointRelation F codeRows codeIndex E a C U h K c w) y i j) :
    pointAt codeRows E a C U h y (fstT i) (sndT i) ∈ theory M x := by
  unfold Matches at hit
  ipra_derive [hit]
  exact (codeMask_iff E a C U h i y).iffMp (pointRelation_active hit).andE₁

theorem entry_point
    (hi : lt i (FirstCover.length (pointRelation F codeRows codeIndex E a C U h K c w) b y)
      ∈ theory M x) :
    let u := entry (pointRelation F codeRows codeIndex E a C U h K c w) b y i
    pointAt codeRows E a C U h y (fstT u) (sndT u) ∈ theory M x :=
  matched_point (entry_spec hi).2.1

theorem point_at_rank {L : PTm 2} {z r D t : PTm 1}
    (point : isometricPoint L (inst1 E y) (inst1 a y)
      (basisTraceGram (inst1 E y) (inst1 C y) (inst1 h y)) U (inst1 h y) D t ∈ theory M x)
    (arg : (y ≐ z) ∈ theory M x) (rank : (U ≐ r) ∈ theory M x) :
    isometricPoint L (inst1 E z) (inst1 a z)
      (basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z)) r (inst1 h z) D t ∈ theory M x := by
  ipra_derive [point,arg,rank]
  ipra_rw [← inst1_congr E arg,← inst1_congr a arg,← inst1_congr C arg,← inst1_congr h arg,← rank]
    using [subst_isometricPoint,subst_basisTraceGram]
  exact point

theorem isometric_point_congr {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2}
    {E a H h U V r s : PTm n}
    (row : Γ ⊢[PRAAx] r ≐ s) (rank : Γ ⊢[PRAAx] U ≐ V)
    (point : Γ ⊢[PRAAx] isometricPoint L E a H V h (fstT s) (sndT s)) :
    Γ ⊢[PRAAx] isometricPoint L E a H U h (fstT r) (sndT r) := by
  ipra_rw [row,rank] using [subst_isometricPoint,subst_fstT,subst_sndT]
  exact point

#print axioms isometric_point_congr
#print axioms matched_point
#print axioms entry_point
#print axioms point_at_rank

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
