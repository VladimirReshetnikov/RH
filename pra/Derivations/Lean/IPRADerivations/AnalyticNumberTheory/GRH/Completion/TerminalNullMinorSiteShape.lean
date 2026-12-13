import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteAction

/-! Keep the original source enumeration exactly, including when the dimensions differ between columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarData subst_scalarFields scalar_fields_at)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable)
open TerminalFillingProductAction (columnData subst_columnData columnValid subst_columnValid fillingValid
  subst_fillingValid dimension subst_dimension height subst_height valid_at selection_transport
  sameColumnShape retainedFillingCount subst_retainedFillingCount retained_count_of_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem action_shape (X D b d z : PTm n) :
    Γ ⊢[PRAAx] sameColumnShape (action X D b d z) D d := by
  unfold sameColumnShape
  ipra_enter [hj] using [subst_action]
  ipra_scope j sh Δ shifting [X,D,b,d,z]
  have p := size_at X' D' b' d' z' j hj
  exact .andI p.fstE p.sndE

theorem action_valid (X D b d z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    Γ ⊢[PRAAx] fillingValid (action X D b d z) d := by
  unfold fillingValid
  ipra_enter [hj] with [hd] using [subst_fillingValid,subst_action]
  ipra_scope j sh Δ shifting [X,D,b,d,z]
  have p := size_at X' D' b' d' z' j hj
  have ok := valid_at D' d' j hd hj
  exact .andI (selection_transport (field_at X' D' b' d' z' j 2 hj) p.sndE p.fstE ok.andE₁)
    (selection_transport (field_at X' D' b' d' z' j 3 hj) p.sndE p.fstE ok.andE₂)

theorem action_count (X D b d z : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount (action X D b d z) d ≐ retainedFillingCount D d :=
  retained_count_of_shape _ _ _ (action_shape _ _ _ _ _)

theorem action_index (X D b d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] lt i (retainedFillingCount (action X D b d z) d) :=
  lt_congr (.eqRefl _) (action_count _ _ _ _ _).eqSymm hi

#print axioms action_shape
#print axioms action_valid
#print axioms action_count
#print axioms action_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
