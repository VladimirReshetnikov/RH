import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransportProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionColumns

/-! A direction family preserving all live positive-height selectors
preserves every coloured filling of bounded height. At height zero
the two selected tables coincide without any preservation hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionSemiFillingSplits (colouredFilling subst_colouredFilling)
open SourceCoefficientReductionUniqueMonomial (heightsWithin subst_heightsWithin heights_within_at)
open private tables_eq_of_cells from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preservedAt (p F S H V U m h : PTm n) :=
  Fm.all (selectorRange (var 0) (Syn.shift h) (Syn.shift m) ⟶
    liftDet (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (selectedDirections (entry (Syn.shift V) (Syn.shift h)) (var 0) (Syn.shift h)) (Syn.shift h) ≐
    liftDet (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (selectedDirections (Syn.shift U) (var 0) (Syn.shift h)) (Syn.shift h))
ipra_subst preservedAt [Syn.subst_shift,Syn.shift_subst,subst_selectorRange,subst_liftDet,
  subst_selectedDirections,subst_entry]

def selectorsPreserved (p F S H V U m N : PTm n) :=
  Fm.all ((le one (var 0) ⋏ le (var 0) (Syn.shift N)) ⟶
    preservedAt (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (Syn.shift V) (Syn.shift U) (Syn.shift m) (var 0))
ipra_subst selectorsPreserved [Syn.subst_shift,Syn.shift_subst,subst_preservedAt]

private theorem selected_empty (V U R : PTm n) :
    Γ ⊢[PRAAx] selectedDirections V R zero ≐ selectedDirections U R zero := by
  apply tables_eq_of_cells
  ipra_enter [ha,_hk] using [subst_table,subst_cell]
  exact lt_zero_absurd _ ha

theorem selectors_preserved_at (p F S H V U m N h R : PTm n)
    (same : Γ ⊢[PRAAx] selectorsPreserved p F S H V U m N)
    (hh : Γ ⊢[PRAAx] le h N) (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    Γ ⊢[PRAAx] liftDet p F S H (selectedDirections (entry V h) R h) h ≐
      liftDet p F S H (selectedDirections U R h) h := by
  ipra_rcases lt_or_eq_of_le (zero_le h) as pos | empty with [same,hh,hr]
  · have live : _ ⊢[PRAAx] le one h ⋏ le h N := .andI pos hh
    have s : lt zero h :: Γ ⊢[PRAAx] preservedAt p F S H V U m h := by
      ipra_elim same at h with [live] using [selectorsPreserved,subst_preservedAt]
    ipra_elim s at R with [hr] using [preservedAt,subst_selectorRange,subst_selectedDirections,
      subst_entry,subst_liftDet]
  · ipra_rw [empty.eqSymm] using [subst_liftDet,subst_selectedDirections,subst_entry]
    ipra_rw [selected_empty (entry V zero) U R] using [subst_liftDet]

theorem direction_agreement_of_selectors (p F S H V U A R C K m N d : PTm n)
    (same : Γ ⊢[PRAAx] selectorsPreserved p F S H V U m N)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin A d N) :
    Γ ⊢[PRAAx] directionAgreement p F S H V U A R d := by
  unfold directionAgreement
  ipra_enter [hj] with [same,colour,heights] using [subst_selectorsPreserved,subst_colouredFilling,
    subst_heightsWithin,subst_liftDet,subst_selectedDirections,subst_entry]
  exact selectors_preserved_at _ _ _ _ _ _ _ _ _ _ same
    (heights_within_at _ _ _ _ heights hj) (coloured_selector_range _ _ _ _ _ _ _ colour hj)

theorem transport_direction_product (p F S H V U A R C K m N d : PTm n)
    (same : Γ ⊢[PRAAx] selectorsPreserved p F S H V U m N)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d)
    (heights : Γ ⊢[PRAAx] heightsWithin A d N) :
    Γ ⊢[PRAAx] variableDirectionProduct p F S H V A R d ≐ directionProduct p F S H U A R d :=
  variable_direction_product _ _ _ _ _ _ _ _ _
    (direction_agreement_of_selectors _ _ _ _ _ _ _ _ _ _ _ _ _ same colour heights)

#print axioms selectors_preserved_at
#print axioms direction_agreement_of_selectors
#print axioms transport_direction_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
