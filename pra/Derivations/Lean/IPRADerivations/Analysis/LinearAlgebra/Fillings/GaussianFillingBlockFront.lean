import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtensionSpan
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileShift

/-! # The flag space of a diagram after inserting full columns

A common increase of three row profiles gives the required front
heights in every group. A pure dimension increase inserts no columns. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (prepend subst_prepend transpose_full three_prepend)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.ThreeBlocks (body data subst_data)
open GaussianFillingAction (flagProjection labelled)
open GaussianFillingBlocks (diagram subst_diagram height_at valid assigned groups tag)
open GaussianFillingBranch (initial_columns)
open GaussianFixedColumns (carries)
open TerminalFillingProductAction (subst_height retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W N L B x y s : PTm n} {f g h : PTm 2}

theorem empty_front (E r M W : PTm n) : Γ ⊢[PRAAx] frontFull E r M W zero := by
  unfold frontFull
  ipra_enter [_hi,hb] using [subst_height,subst_entry,rem]
  exact lt_irrefl _ _ (lt_of_le_of_lt (zero_le _) hb)

theorem three_front (M W T a b : PTm n)
    (hf : Γ ⊢[PRAAx] prepend f f N L B x y)
    (hg : Γ ⊢[PRAAx] prepend g g N L B x y)
    (hh : Γ ⊢[PRAAx] prepend h h N L B x y) :
    Γ ⊢[PRAAx] frontFull (diagram (body f g h) M W L T (data a b y)) L M W B := by
  unfold frontFull
  ipra_enter [hi,hb] with [hf,hg,hh] using
    [subst_height,subst_entry,subst_diagram,subst_data,subst_prepend,rem]
  ipra_scope i sh Δ shifting [W,a,b]
  exact (height_at _ _ _ _ hi).eqTrans
    (transpose_full (three_prepend (quo i W') a' b' hf hg hh) hb)

theorem diagram_carries (hn : Γ ⊢[PRAAx] le N L) (hl : Γ ⊢[PRAAx] le L s)
    (a : Γ ⊢[PRAAx] aligned (diagram f M W N L x) (diagram g M W L s y) M W B)
    (full : Γ ⊢[PRAAx] frontFull (diagram g M W L s y) L M W B) :
    let D := diagram f M W N L x
    let E := diagram g M W L s y
    let d := M*W
    let P := flagProjection (labelled tag D (groups M L) d M W) d
    let Q := flagProjection (labelled tag E (groups M s) d M W) d
    Γ ⊢[PRAAx] carries (embedding D E M W B) P Q
      (retainedFillingCount E d) (retainedFillingCount D d) :=
  extension_carries (valid f M W x hn) (valid g M W y hl)
    (fits_diagram f M W x hn) (fits_diagram g M W y hl) a full
    (assigned f M W N L x) (assigned g M W L s y) hl
    (initial_columns f M W N L x) (initial_columns g M W L s y)

#print axioms empty_front
#print axioms three_front
#print axioms diagram_carries

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
