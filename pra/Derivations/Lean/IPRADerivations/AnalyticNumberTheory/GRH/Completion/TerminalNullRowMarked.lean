import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedTransfer

/-! The weighted sum of the lifted determinant products equals the original table evaluation. The marked labels and the common table horizon supply the bounds for all rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open HeckeColengthResidueAlgebra (product_congr)
open TerminalBorderingColumns (columnCount subst_columnCount)
open TerminalDiagramRadix (diagramRadix diagramDegree subst_diagramRadix)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalSourceFamilyTable (profile horizon subst_profile subst_horizon)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)
open SourceCoefficientReductionInverseCap (markedTable markedHorizon subst_markedTable subst_markedHorizon)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p F S H J v D U T r c m P N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (valid : Γ ⊢[PRAAx] sourceInputsValid D U T r c m)
    (mark : Γ ⊢[PRAAx] markedRowsValid D P (columnCount (profile T r c)) N)
    (hl : Γ ⊢[PRAAx] le (succ (markedHorizon D P (columnCount (profile T r c)) N))
      (pw (diagramRadix D (columnCount (profile T r c))) v))
    (fit : Γ ⊢[PRAAx] le (pw p J * succ (markedHorizon D P (columnCount (profile T r c)) N)) F)
    (cap : Γ ⊢[PRAAx] le (pw p J * pw (diagramRadix D (columnCount (profile T r c)))
      (directionStride m (horizon T))) F)

include hp valid mark hl fit cap

theorem marked_row_product (i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    let d := columnCount (profile T r c)
    let b := diagramRadix D d
    let L := succ (markedHorizon D P d N)
    Γ ⊢[PRAAx] fillingProduct p F S H J (entry (diagramPolynomials D P d N) i) b d ≐
      evaluateRow p F S H J b v (markedTable D P d N) N L i := by
  intro d b L
  have labels := marked_direction_labels D U T r c m P N i valid mark hi
  have bound := Order.lt_succ_of_le (marked_horizon_covers D P d N i hi)
  have room := lt_of_lt_of_le (Order.mul_lt_mul_left
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) J) bound) fit
  exact (filling_vector p F S H J _ (succ (diagramDegree D d)) d _ hp cap room
    labels.andE₁ labels.andE₂).eqTrans (evaluate_marked_row p F S H J v D P d N i hp hl fit hi).eqSymm

theorem marked_row_products (A : PTm n) :
    let d := columnCount (profile T r c)
    let b := diagramRadix D d
    let L := succ (markedHorizon D P d N)
    Γ ⊢[PRAAx] evaluateRows p F S H J b v A (markedTable D P d N) N L ≐
      rowProducts p F S H J A (diagramPolynomials D P d N) b d N := by
  intro d b L
  refine evaluate_combination rowProductWeight rowProductBody _ _ _ _ _ _ _ _ _ _ _ _
    hp (Common.one_le_succ _) hl fit ?_
  unfold rowCombination
  dsimp only [d,b,L]
  ipra_enter [hi] with [hp,valid,mark,hl,fit,cap] using [Fermat.subst_prime,subst_rowProductData,
    subst_diagramPolynomials,subst_diagramRadix,subst_markedTable,subst_markedHorizon,subst_evaluateRow,
    subst_sourceInputsValid,subst_markedRowsValid,subst_columnCount,subst_profile,subst_horizon,
    subst_directionStride]
  ipra_scope i sh Δ shifting [p,F,S,H,J,v,D,U,T,r,c,m,P,N]
  exact .andI (row_product_weight _ _ _ _ _ _ _ _ _ _)
    ((row_product_body _ _ _ _ _ _ _ _ _ _).eqTrans
      (marked_row_product p' F' S' H' J' v' D' U' T' r' c' m' P' N' hp valid mark hl fit cap i hi))

#print axioms marked_row_product
#print axioms marked_row_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
