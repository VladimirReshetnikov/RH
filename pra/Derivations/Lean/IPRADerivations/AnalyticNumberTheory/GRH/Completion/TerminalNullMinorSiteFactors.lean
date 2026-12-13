import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteShape

/-! Read both determinant factors using the rows at the very same retained ordinal of the original diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct subst_choiceData)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open TerminalFillingMinorAction (minorTable subst_minorTable)
open TerminalFillingDiagramRows (decodedFilling subst_decodedFilling)
open TerminalFillingProductAction (fillingValid subst_fillingValid dimension subst_dimension height subst_height
  retainedFillingCount subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord
  fillingRadix subst_fillingRadix leftFillingTerm rightFillingTerm compact_right_minor_at)
open private decoded_column_of_shape from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramFactors

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftMinor (X D d i j : PTm n) :=
  let c := entry D j
  scalarDet (minorTable (entry X j) (scalarFields (fstT c) 2)
    (entry (decodedFilling D d i) j) (dimension c) (height c)) (height c)
ipra_subst leftMinor

def rightMinor (D b d z i j : PTm n) :=
  let c := entry D j
  scalarDet (minorTable (rightMatrix c b z) (entry (decodedFilling D d i) j)
    (scalarFields (fstT c) 3) (dimension c) (height c)) (height c)
ipra_subst rightMinor

def choice (A d i : PTm n) := choiceData (fillingRadix A d) (retainedFillingWord A d i) A
ipra_subst choice

theorem left_minor (X D b d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 (choiceBody leftFillingTerm) j (choice (action X D b d z) d i) ≐
      leftMinor X D d i j := by
  have e := size_at X D b d z j hj
  have k := action_index X D b d z i hi
  refine (MinorSubst.compact_left_minor_at _ _ _ _ k hj).eqTrans ?_
  exact MinorSubst.minor_congr (field_at X D b d z j 0 hj) (field_at X D b d z j 2 hj)
    (decoded_column_of_shape _ _ _ _ _ (action_shape _ _ _ _ _) k hj) e.fstE e.sndE

theorem right_minor (X D b d z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 (choiceBody rightFillingTerm) j (choice (action X D b d z) d i) ≐
      rightMinor D b d z i j := by
  have e := size_at X D b d z j hj
  have k := action_index X D b d z i hi
  refine (compact_right_minor_at _ _ _ _ k hj).eqTrans ?_
  exact MinorSubst.minor_congr (field_at X D b d z j 1 hj)
    (decoded_column_of_shape _ _ _ _ _ (action_shape _ _ _ _ _) k hj)
    (field_at X D b d z j 3 hj) e.fstE e.sndE

#print axioms left_minor
#print axioms right_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
