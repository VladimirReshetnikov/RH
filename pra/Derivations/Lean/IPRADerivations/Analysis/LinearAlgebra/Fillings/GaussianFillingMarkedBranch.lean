import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRestrictionImage
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedMap

/-! # Restriction in the marked bases of two labelled diagrams

The source certificate gives integer coordinates. The target
certificate proves that expansion from those coordinates recovers
the original restricted columns. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction
open GaussianIntegerCells (integerRect subst_integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingProductAction (retainedFillingCount fillingValid)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D E F d M y a P Q N K U Z V T : PTm n} {g : PTm 2}

theorem restriction_marked_integer (Q K : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (seed : Γ ⊢[PRAAx] clearsSeed g A D E d M y a)
    (src : let L := labelled g D F d M y
      Γ ⊢[PRAAx] diagramCertificateBit L P (diagramRadix L d) d N U Z ≐ one) :
    let L := labelled g D F d M y
    let J := labelled g A E d M y
    let R := restrictionMatrix g A D E d M y a
    Γ ⊢[PRAAx] integerRect (markedMap R J d Q K L d N Z) K N := by
  refine markedMap_integer _ _ _ _ src ?_
  ipra_rw [labelled_count g A E d M y,labelled_count g D F d M y] using
    [subst_integerRect,subst_rightMap]
  exact restriction_integral ha hd b r init c h u (le_refl _) seed

theorem restriction_marked_exact (D F M a Z N : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hq : Γ ⊢[PRAAx] markedRowsValid (labelled g A E d M y) Q d K)
    (tgt : let J := labelled g A E d M y
      Γ ⊢[PRAAx] diagramCertificateBit J Q (diagramRadix J d) d K V T ≐ one) :
    let L := labelled g D F d M y
    let J := labelled g A E d M y
    let R := restrictionMatrix g A D E d M y a
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] same (rightMap (markedColumns J d K T) (markedMap R J d Q K L d N Z) k K N)
      (rightMap R (markedColumns L d N Z) k (retainedFillingCount D d) N) k N := by
  have fixed := restriction_fixed (Γ := Γ) g A D E d M y a
    (markedColumns (labelled g D F d M y) d N Z) N
  have result := markedMap_exact (Γ := Γ) (D := labelled g D F d M y) (d := d) (N := N)
    (R := restrictionMatrix g A D E d M y a) Z (labelled_valid g E M y ha) hq tgt
  have out := result (by
    ipra_rw [labelled_count g A E d M y,labelled_count g D F d M y] using [subst_same,subst_rightMap]
    exact fixed)
  ipra_rw [labelled_count g A E d M y,labelled_count g D F d M y] at out using [subst_same,subst_rightMap]
  exact out

#print axioms restriction_marked_integer
#print axioms restriction_marked_exact

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
