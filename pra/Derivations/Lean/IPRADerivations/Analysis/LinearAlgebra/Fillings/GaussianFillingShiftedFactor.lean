import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionMinor
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingShiftedSlots

/-! # Selected minors in the enlarged diagram

A new column selects the full old square. For a copied column the
selector and the flag column both fit in the same old corner. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (quotient_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianFillingAction (assignedDimensions factor byGroup byGroup_at
  initialFilling initialFilling_at initialFilling_valid)
open GaussianFillingBlocks (tag groups)
open GaussianInitialSelectors (initialRows subst_initialRows)
open GaussianScalarDeterminant (scalarDet)
open TerminalFillingDiagramRows (diagramRowValid diagram_row_at)
open TerminalFillingProductAction (dimension height selection_transport)
open TerminalNullFrame.MinorSubst (minor_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E P X Y M W B r s i t : PTm n}

private theorem initial_eq {h k : PTm n} (a : Γ ⊢[PRAAx] h ≐ k) :
    Γ ⊢[PRAAx] initialRows h ≐ initialRows k := by
  ipra_rw [a] using [subst_initialRows]

theorem new_factor (P : PTm n) (full : Γ ⊢[PRAAx] frontFull E r M W B)
    (dim : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s) (data : Γ ⊢[PRAAx] corners Y X r M W)
    (ht : Γ ⊢[PRAAx] lt t (M*W)) (front : Γ ⊢[PRAAx] lt (rem t W) B) :
    Γ ⊢[PRAAx] factor E Y (extend E P (M*W) W B) (initialFilling E (M*W)) t ≐
      scalarDet (entry X (quo t W)) r := by
  have size := frontFull_at full ht front
  exact (minor_congr (.eqRefl _) ((initial_column E P ht front).eqTrans (initial_eq size))
    ((initialFilling_at E ht).eqTrans (initial_eq size)) (group_dimension dim ht) size).eqTrans
    (minor_full (corners_at data ht) h)

theorem copied_factor (valid : Γ ⊢[PRAAx] diagramRowValid D P (M*W))
    (fit : Γ ⊢[PRAAx] fits D (M*W)) (a : Γ ⊢[PRAAx] aligned D E M W B)
    (src : Γ ⊢[PRAAx] assignedDimensions tag D (groups M r) (M*W) W)
    (tgt : Γ ⊢[PRAAx] assignedDimensions tag E (groups M s) (M*W) W)
    (h : Γ ⊢[PRAAx] le r s) (data : Γ ⊢[PRAAx] corners Y X r M W)
    (ht : Γ ⊢[PRAAx] lt t (M*W)) (copy : Γ ⊢[PRAAx] le B (rem t W)) :
    Γ ⊢[PRAAx] factor E Y (extend E P (M*W) W B) (initialFilling E (M*W)) t ≐
      factor D (byGroup tag X (M*W) W) P (initialFilling D (M*W)) (monus t B) := by
  ipra_rcases backward a ht copy as ⟨hi,matchSlot⟩
  have size := matchSlot.andE₁
  have rp := group_dimension src hi
  have hp := selection_transport (.eqRefl _) (.eqRefl _) rp.eqSymm
    (diagram_row_at _ _ _ _ valid hi)
  have hq := selection_transport (.eqRefl _) (.eqRefl _) rp.eqSymm
    (diagram_row_at _ _ _ _ (initialFilling_valid fit) hi)
  have col := (initialFilling_at E ht).eqTrans ((initial_eq size.eqSymm).eqTrans
    (initialFilling_at D hi).eqSymm)
  have mat := byGroup_at tag X W hi
  rw [tag,quotient_at] at mat
  have mx := mat.eqTrans (entry_congr (.eqRefl _) (copied_group ht copy))
  exact ipra_chain [minor_congr (.eqRefl _) (shifted_column E P ht copy) col
      (group_dimension tgt ht) size.eqSymm,
    minor_grow (corners_at data ht) h hp hq,
    ← minor_congr mx (.eqRefl _) (.eqRefl _) rp (.eqRefl _)]

#print axioms initial_eq
#print axioms new_factor
#print axioms copied_factor

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
