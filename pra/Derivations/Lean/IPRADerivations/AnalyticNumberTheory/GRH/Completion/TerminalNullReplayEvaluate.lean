import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySum

/-! With a determinant-preserving change at each height, evaluate the marked table directly as the weighted sum of the changed products. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)
open TerminalFillingMarkedPairedRows (markedSourceRows subst_markedSourceRows)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open TerminalSourceFamilyTable (profile horizon subst_profile subst_horizon)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open SourceCoefficientReductionInverseCap (markedTable markedHorizon subst_markedHorizon subst_markedTable)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p F S H J v D U T r c m P N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (valid : Γ ⊢[PRAAx] sourceInputsValid D U T r c m)
    (mark : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile T r c)) N)
    (hl : Γ ⊢[PRAAx] le (succ (markedHorizon D P (columnCount (profile T r c)) N))
      (pw (diagramRadix D (columnCount (profile T r c))) v))
    (fit : Γ ⊢[PRAAx] le (pw p J * succ (markedHorizon D P (columnCount (profile T r c)) N)) F)
    (cap : Γ ⊢[PRAAx] le (pw p J * pw (diagramRadix D (columnCount (profile T r c)))
      (directionStride m (horizon T))) F)

    (W : PTm n)
    (same : Γ ⊢[PRAAx] selectorsPreserved p F S H W
      (kroneckerRows p J (diagramRadix D (columnCount (profile T r c))) F m (horizon T) zero)
      m (horizon T))

include hp valid mark hl fit cap same

theorem evaluate_transport (A : PTm n) :
    let d := columnCount (profile T r c)
    let b := diagramRadix D d
    let L := succ (markedHorizon D P d N)
    Γ ⊢[PRAAx] evaluateRows p F S H J b v A (markedTable D P d N) N L ≐
      transportSum p F S H W A D P U d N := by
  intro d b L
  refine evaluate_combination rowProductWeight transportBody _ _ _ _ _ _ _ _ _ _ _ _
    hp (Common.one_le_succ _) hl fit ?_
  unfold rowCombination
  dsimp only [d,b,L]
  ipra_enter [hi] with [hp,valid,mark,hl,fit,cap,same] using [Fermat.subst_prime,subst_transportData,
    subst_selectorsPreserved,subst_kroneckerRows,subst_diagramRadix,subst_markedTable,subst_markedHorizon,
    subst_evaluateRow,subst_sourceInputsValid,subst_markedRowsValid,subst_columnCount,subst_profile,
    subst_horizon,subst_directionStride]
  ipra_scope i sh Δ shifting [p,F,S,H,J,v,D,U,T,r,c,m,P,N,W]
  refine .andI (transport_weight _ _ _ _ _ _ _ _ _ _ _ i) ?_
  refine (transport_body _ _ _ _ _ _ _ _ _ _ _ i).eqTrans ?_
  exact (marked_transport_product p' F' S' H' J' _ W' D' U' T' r' c' m' P' N' i
    valid mark hi same).eqTrans
    (marked_row_product p' F' S' H' J' v' D' U' T' r' c' m' P' N' hp valid mark hl fit cap i hi)

#print axioms evaluate_transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
