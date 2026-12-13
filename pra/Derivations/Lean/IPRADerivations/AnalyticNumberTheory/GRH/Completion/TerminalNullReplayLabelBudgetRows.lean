import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudgetHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionRows

/-! The common rectangular budget works for each direction used at the site.
The maximum height may include unused rows, provided it stays within both input dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SiteRead (labeledRow labeledRows subst_labeledRow subst_labeledRows)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open private labelRow from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity subst_identity identity_lookup)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalSourceFamilyTable (columns subst_columns)
open TerminalFillingPolynomialMinor (exponentAt subst_exponentAt)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open MinorSite (diagram subst_diagram count subst_count radix)
open MinorAxis (setup subst_setup)
open MinorSource (records subst_records)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem canonical_pairs (D E V G C m Q b S q c s j : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j (count D s))
    (canonical : Γ ⊢[PRAAx] diagram D s ≐ cellDiagram S q c)
    (column : Γ ⊢[PRAAx] lt j (columns S)) (limited : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] pairedPrefix (entry (entry E s) s) (identity m) m := by
  unfold pairedPrefix labelRow
  ipra_enter [hr,hk] with [shape,hs,hj,canonical,column,limited] using
    [subst_setup,subst_records,subst_count,subst_diagram,subst_cellDiagram,subst_columns,subst_identity]
  exact (full_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape hs hj canonical column limited hr hk).eqTrans
    (congrPairT (identity_lookup _ _ hr).eqSymm (.eqRefl _))

private theorem labeled_cell (p J b F m N E k r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (pairs : Γ ⊢[PRAAx] pairedPrefix E (identity m) m)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt k m) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] le (pw p J * exponentAt E b r k) (pw p J * pw b (pairT m N)) ⋏
      cell (kroneckerRows p J b F m N zero) k r ≐ coordinateVector F
        (pw p J * exponentAt E b r k) := by
  have label := (paired_prefix_at _ _ _ _ _ pairs hr hc).eqTrans
    (congrPairT (identity_lookup _ _ hr) (.eqRefl _))
  refine .andI (mul_le_mul_left _ (pw_le_pw_exp hb (le_congr label.eqSymm (.eqRefl _)
    (pairT_mono (le_of_lt hr) (le_of_lt hk))))) ?_
  refine (kronecker_first _ _ _ _ _ _ _ _ hr hk).eqTrans ?_
  unfold kroneckerWeight exponentAt
  ipra_congr (coordinateVector (var 0) (var 1) : PTm 2)
    with [.eqRefl F, congrMul (.eqRefl (pw p J)) (congrPw (.eqRefl b) label.eqSymm)]
    using [subst_coordinateVector]

theorem kronecker_rows (p J b F m N E h : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (pairs : Γ ⊢[PRAAx] pairedPrefix E (identity m) m)
    (hm : Γ ⊢[PRAAx] le h m) (hN : Γ ⊢[PRAAx] le h N) :
    Γ ⊢[PRAAx] labeledRows F m (kroneckerRows p J b F m N zero) h
      (pw p J * pw b (pairT m N)) (pw p J) E b := by
  unfold labeledRows labeledRow
  ipra_enter [hk,hr] with [hb,pairs,hm,hN] using [subst_kroneckerRows,subst_pairedPrefix,
    subst_identity,subst_cell,subst_coordinateVector,subst_exponentAt]
  exact labeled_cell _ _ _ _ _ _ _ _ _ hb pairs hr (lt_of_lt_of_le hk hm) (lt_of_lt_of_le hk hN)

#print axioms canonical_pairs
#print axioms kronecker_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
