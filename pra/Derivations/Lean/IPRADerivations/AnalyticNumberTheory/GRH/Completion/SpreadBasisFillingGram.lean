import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingOrthogonalInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisFillingReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIdentityInputs

/-! # The metric of the common rectangular measurements

Orthogonal colour matrices and determinant factors of square one
preserve the metric computed on the selected filling columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDeterminantFamily (orthogonal subst_orthogonal weight_square scale_gram)
open RationalFillingAction (orthogonalInputs subst_orthogonalInputs action_isometry)
open RationalFullRankSolver (blockBases)
open RationalImageIntersection (blockGrams rectBlocks_gram)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricPairing (pairing_isometry)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalReferenceGram (count subst_count selected)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d C Q k f r i : PTm n}

def orthogonalLists (D d C Q k f r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    orthogonalInputs (Syn.shift D) (entry (Syn.shift C) (var 0)) (Syn.shift d) ⋏
    orthogonal (entry (Syn.shift Q) (var 0)) (Syn.shift k) (Syn.shift f))

ipra_subst orthogonalLists [Syn.shift_subst,Syn.subst_shift,subst_orthogonalInputs,
  subst_orthogonal,subst_entry]

theorem orthogonal_at (h : Γ ⊢[PRAAx] orthogonalLists D d C Q k f r) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] orthogonalInputs D (entry C i) d ⋏ orthogonal (entry Q i) k f := by
  ipra_elim h at i with [hi] using [orthogonalLists,subst_orthogonalInputs,subst_orthogonal,subst_entry]

theorem twisted_gram (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hc : Γ ⊢[PRAAx] orthogonalInputs D C d) (hq : Γ ⊢[PRAAx] orthogonal Q k f) :
    let b := retainedFillingCount D d
    let m := count D d
    Γ ⊢[PRAAx] matEq (metricGram (identityMat b) (twistedTest D d C Q k f) b m) (metric D d) m m := by
  intro b m
  have iso := scale_gram (weight_square hq) (action_isometry D C d hd hc)
  exact matEq_symm (pairing_isometry _ _ _ (selected D d) (selected D d) b b m iso)

theorem readout_gram (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] orthogonalLists D d C Q k f r) :
    let b := retainedFillingCount D d
    let m := count D d
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (r*b)) (readout D d C Q k f r) (r*b) (r*m))
      (blockBases (metricList D d r) m r) (r*m) (r*m) := by
  dsimp only [readout]
  refine rectBlocks_gram ?_
  unfold blockGrams
  ipra_enter [hi] with [hd,h] using [subst_fillingValid,subst_orthogonalLists,subst_readList,
    subst_metricList,subst_matEq,subst_metricGram,subst_identityMat,subst_retainedFillingCount,
    subst_count,subst_entry]
  ipra_scope i sh Δ shifting [D,d,C,Q,k,f]
  ipra_rw [readList_at D' d' C' Q' k' f' hi,metricList_at D' d' hi] using
    [subst_matEq,subst_metricGram]
  have ortho := orthogonal_at h hi
  exact twisted_gram hd ortho.andE₁ ortho.andE₂

#print axioms twisted_gram
#print axioms readout_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
