import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselInverseAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPullAdjoint

/-! Taking the adjoint of a compressed action at the inverse
recovers the original amplitude. The frame is rectangular
and may have noncanonical entries. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadSingular (field subst_field nonempty)
open SpreadMatrixTrace (same subst_same read chain flip pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadTranslatedUnitary (isometry subst_isometry)
open SpreadInducedAction (identity_of_same same_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem frame_adjoint (X B Z M d : PTm n)
    (h : Γ ⊢[PRAAx] same (adjoint X M M) B M M) :
    let L := adjoint Z M d
    Γ ⊢[PRAAx] same (adjoint (rightMap L (rightMap X Z M M d) d M d) d d)
      (rightMap L (rightMap B Z M M d) d M d) d d := by
  intro L
  refine chain (reverse_product L (rightMap X Z M M d) d M d) ?_
  refine chain (post (adjoint L d M) d (reverse_product X Z M M d)) ?_
  refine chain (SpreadNeighborPullAdjoint.absorb (rightMap L (adjoint X M M) d M M) Z d M d) ?_
  exact chain (assoc _ _ _ _ _ _ _) (pre L d (post Z d h))

theorem frame_read (D : PTm 2) (g Y M d y : PTm n) :
    Γ ⊢[PRAAx] same (inst2 (amplitude D) g (frameData Y M d y))
      (rightMap (adjoint Y M d) (rightMap (inst2 D g y) Y M M d) d M d) d d := by
  ipra_rw [amplitude_at D g Y M d y,moved_at D g Y M d y] using [subst_same,subst_rightMap]
  exact same_self _ _ _

theorem amplitude_inverse (D : PTm 2) (p N s M d Y y g : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] unitary D (survivors p N s) M (parameters p N s) y)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let j := inst2 inverseIndex g (parameters p N s)
    let a := frameData Y M d y
    Γ ⊢[PRAAx] same (adjoint (inst2 (amplitude D) j a) d d) (inst2 (amplitude D) g a) d d := by
  intro j a
  refine chain (star (frame_read D j Y M d y)) ?_
  exact chain (frame_adjoint _ _ Y M d (inverse_action D p N s M y g f h hg))
    (flip (frame_read D g Y M d y))

#print axioms frame_adjoint
#print axioms amplitude_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
