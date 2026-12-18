import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianStableColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRetainedIsometries

/-! # Orthonormality of compressed translations on a retained set -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation args permutes_ranks factorRank subst_factorRank)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalProjectedEnergy.Regular (pointAction pointAction_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i W s x y : PTm n} {K : PTm 2}

def stableTranslations (K : PTm 2) (W s q p d f x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    stableColumns (Syn.shift W) N (Syn.shift s) (inst2 (pointAction (permutation true)) (var 0)
      (pairT N (args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)))))

ipra_subst stableTranslations [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,subst_factorRank,
  subst_inst2,subst_stableColumns,Simultaneous.subst_args]

theorem point_isometry (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p d f)) :
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] isMetricIsometry (identityMat N)
      (inst2 (pointAction (permutation true)) i (pairT N (args q p d f))) N := by
  have pi := permutes_ranks hq hp hi
  dsimp only
  ipra_rw [pointAction_at] using [subst_isMetricIsometry]
  exact RationalPermutationMatrix.isometry (.andI pi.andE₂.andE₁
    (.andI pi.andE₁ (.andI pi.andE₂.andE₂.andE₂ pi.andE₂.andE₂.andE₁)))

theorem isometries_of_stable (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (stable : Γ ⊢[PRAAx] stableTranslations K W s q p d f x y) :
    let N := Simultaneous.total q p d f
    let t := orbitData (identityMat N) W N s (pairT N (args q p d f))
    Γ ⊢[PRAAx] retainedIsometries (compressions (pointAction (permutation true))) K
      s q p d f t x y := by
  dsimp only [retainedIsometries]
  ipra_enter [hi,hx,hy] with [hq,hp,h] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_factorRank,subst_inst2,subst_orthonormal,subst_orbitData,subst_identityMat,subst_columnGram,
    subst_stableTranslations]
  have commute := ((stable.allOpen.wk.wk.wk.impE hi).impE hx).impE hy
  ipra_rw [compressions_at] using [subst_orthonormal]
  exact compression_orthonormal h commute (point_isometry hq hp hi)

#print axioms point_isometry
#print axioms isometries_of_stable

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
