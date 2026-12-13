import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkXiTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkBlockEntries

/-! The input to the transpose criterion may be the concrete sum of
coupling powers. Transform only the original factors, then take powers
and form the retained block directly in Gaussian arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def familyData (A N d U w : PTm n) := pairT (pairT A N) (pairT d (pairT U w))
ipra_subst familyData

def transformFamilyBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  transform (entry (fstT a) (var 0)) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b))

def transformFamily (A N m d U w : PTm n) :=
  sequence transformFamilyBody m (familyData A N d U w)
ipra_subst transformFamily

theorem transform_family_at (A N m d U w i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (transformFamily A N m d U w) i ≐ transform (entry A i) N d U w := by
  refine (sequence_decode transformFamilyBody hi).eqTrans ?_
  ipra_eval [transformFamilyBody,familyData,subst_transform,subst_entry]

theorem weighted_family (A N m d U w : PTm n) :
    Γ ⊢[PRAAx] weightedFamily A (transformFamily A N m d U w) N m d U w := by
  unfold weightedFamily
  ipra_enter [hi] using [subst_weightedEntries,subst_transformFamily,subst_entry]
  ipra_scope i sh Δ shifting [A,N,m,d,U,w]
  ipra_rw [transform_family_at A' N' m' d' U' w' i hi] using [subst_weightedEntries]
  exact weighted_transform _ _ _ _ _

theorem xi_block (W p N A J B m h d U L w : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U)
    (ha : Γ ⊢[PRAAx] supportedFamily A N m d U)
    (hl : Γ ⊢[PRAAx] le L (pw (succ d) U)) :
    let T := transformFamily A N m d U w
    Γ ⊢[PRAAx] evaluatedBlock W (xiTable p N A J B m) N h d U L w ≐
      block (transform W N d U w) (gaussianXi p N T J B m) N h d U L :=
  block_of_entries _ _ _ _ _ _ _ _ _ _ hw (rational_xi p N A J B m d U ha)
    (weighted_transform W N d U w) (weighted_xi _ _ _ _ _ _ _ _ _ _ ha (weighted_family _ _ _ _ _ _)) hl

theorem xi_part {Δ : List (Fm PTm 1)} (W V p N A T J B m h d U L w : PTm 1)
    (hw : Δ ⊢[PRAAx] rationalSupport W N d U)
    (ha : Δ ⊢[PRAAx] supportedFamily A N m d U)
    (hv : Δ ⊢[PRAAx] weightedEntries W V N d U w)
    (ht : Δ ⊢[PRAAx] weightedFamily A T N m d U w)
    (hl : Δ ⊢[PRAAx] le L (pw (succ d) U)) :
    Δ ⊢[PRAAx] markedPart W (xiTable p N A J B m) N h d U L w ≐
      block V (gaussianXi p N T J B m) N h d U L :=
  part_of_entries _ _ _ _ _ _ _ _ _ _ hw (rational_xi p N A J B m d U ha) hv
    (weighted_xi p N A T J B m d U w ha ht) hl

#print axioms transform_family_at
#print axioms weighted_family
#print axioms xi_block
#print axioms xi_part

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
