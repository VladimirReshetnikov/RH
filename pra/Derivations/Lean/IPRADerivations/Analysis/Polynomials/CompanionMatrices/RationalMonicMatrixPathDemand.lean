import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixDemand
import IPRADerivations.Core.RectangularSums

/-! # A common root tolerance for all addresses and paths

Each path stores a matrix list and an initial polynomial column. Sum the
demands of all these loops and add one so empty families are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.RectangularSums (boxSum subst_boxSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pathBody : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  let data := entry (entry (fstT c) (var 0)) (var 1)
  loopDemand (fstT a) (sndT a) (fstT b) (fstT data) (sndT data) (fstT (sndT c)) (sndT b) (sndT (sndT c))

def pathsDemand (F m W t L P R D : PTm n) :=
  succ (boxSum pathBody (length L) P (pairT (pairT (pairT F m) (pairT W t)) (pairT L (pairT R D))))

ipra_subst pathsDemand [subst_boxSum,subst_length,subst_pairT]

theorem pathsDemand_pos (F m W t L P R D : PTm n) :
    Γ ⊢[PRAAx] le one (pathsDemand F m W t L P R D) := Common.one_le_succ _

theorem loop_le (F m W t L P R D k p : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (length L)) (hp : Γ ⊢[PRAAx] lt p P) :
    Γ ⊢[PRAAx] le (loopDemand F m W (fstT (entry (entry L k) p)) (sndT (entry (entry L k) p)) R t D)
      (pathsDemand F m W t L P R D) := by
  let x := pairT (pairT (pairT F m) (pairT W t)) (pairT L (pairT R D))
  have e : Γ ⊢[PRAAx] inst3 pathBody k p x ≐
      loopDemand F m W (fstT (entry (entry L k) p)) (sndT (entry (entry L k) p)) R t D := by
    dsimp only [x]
    ipra_eval! [pathBody,subst_loopDemand,subst_entry]
  have row := le_congr ((Fubini.row_pt pathBody k p x).eqTrans e)
    (oB_at pathBody k P x).eqSymm (sum_term_le (rowB pathBody) hp)
  exact le_trans (le_trans row (sum_term_le (oB pathBody) hk)) (le_succ_self _)

#print axioms subst_pathsDemand
#print axioms pathsDemand_pos
#print axioms loop_le

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
