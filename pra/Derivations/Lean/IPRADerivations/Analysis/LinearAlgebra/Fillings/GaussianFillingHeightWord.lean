import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights
import IPRADerivations.Foundations.TerminalSourceHeightWords

/-! # Packing the column heights of a filling diagram

At any common height bound the diagram gives a legal ordinal.
Reading its digits recovers the heights in their original order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadColumnBasis.Short (heights subst_heights)
open TerminalFillingDiagramRows (diagramHeights subst_diagramHeights height_at)
open TerminalFillingProductAction (height)
open TerminalSourceHeightWords (heightWord subst_heightWord heightSpace boundedHeights
  subst_heightRadix decodedHeights height_word_bound height_decode_pack)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d L k : PTm n}

def diagramOrdinal (D d L : PTm n) := heightWord L d (diagramHeights D d)

ipra_subst diagramOrdinal

theorem diagram_heights_bounded (h : Γ ⊢[PRAAx] heights D d L) :
    Γ ⊢[PRAAx] boundedHeights L d (diagramHeights D d) := by
  unfold boundedHeights
  ipra_enter [hk] with [h] using [subst_heights,subst_heightRadix,subst_diagramHeights,subst_entry]
  exact lt_congr (height_at _ _ _ hk).eqSymm (.eqRefl _) (Order.lt_succ_of_le (height_le h hk))

theorem diagramOrdinal_lt (h : Γ ⊢[PRAAx] heights D d L) :
    Γ ⊢[PRAAx] lt (diagramOrdinal D d L) (heightSpace L d) :=
  height_word_bound _ _ _ (diagram_heights_bounded h)

theorem diagramOrdinal_at (h : Γ ⊢[PRAAx] heights D d L) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (decodedHeights L d (diagramOrdinal D d L)) k ≐ height (entry D k) :=
  (height_decode_pack _ _ _ _ (diagram_heights_bounded h) hk).eqTrans (height_at _ _ _ hk)

#print axioms subst_diagramOrdinal
#print axioms diagram_heights_bounded
#print axioms diagramOrdinal_lt
#print axioms diagramOrdinal_at

end LeanProofs.IPRA.Analysis.GaussianFillingAction
