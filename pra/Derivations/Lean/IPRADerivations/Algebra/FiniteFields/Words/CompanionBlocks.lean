import IPRADerivations.Algebra.FiniteFields.Words.MatrixChart
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesCount

/-! # Lift counts with a direct sum of companion matrices in the upper block

For b copies, the initial kernel has one arbitrary field element per
copy. Thus the stages require only a split sequence of lower maps. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid pos base)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (copies subst_copies homCount copies_count splitMaps cosetSteps upperLeft lowerMap nextMap
   upperRight scaling subtract restore mapData scaleArgs shape map_steps)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H t K w r : PTm n} {U R : PTm 2}

def companionBlocks (p d H b : PTm n) := copies p d b (companionMatrix p d H)

ipra_subst companionBlocks [subst_copies,subst_companionMatrix]

theorem companion_blocks_count (b : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] homCount p (d*b) d (companionBlocks p d H b) (companionMatrix p d H) ≐
      pw (pw p d) b :=
  copies_count b (pos h) h.andE₂.andE₁ (field_chart h)

theorem companion_lift_steps (b : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] splitMaps U R p d t K w r) :
    Γ ⊢[PRAAx] cosetSteps upperLeft (lowerMap U scalarMatrix) (nextMap U scalarMatrix) upperRight R
      (scaling scalarMatrix) (scaling inverseMatrix) subtract restore p (d*b) d t (pw p d) b K
      (mapData p (d*b) d t (companionBlocks p d H b) (companionMatrix p d H) w (fieldData p d H)) r
      (scaleArgs p (d*b) d (fieldData p d H)) (shape p (d*b) d) :=
  map_steps (base h) (field_system h) (companion_blocks_count b h) hr

#print axioms companion_blocks_count
#print axioms companion_lift_steps

end LeanProofs.IPRA.Algebra.FiniteFields
