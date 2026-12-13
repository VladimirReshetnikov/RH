import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotFrame

/-! At the precision fixed by the target numerator the changed sample is a weighted sum of actual determinant products. The ambient degree has to accommodate the original row labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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
open TerminalSourceRawFibreCoverage (raw_fibre_marking_valid)
open SourceCoefficientReductionPivotDiagram (valid_fibre_coverage)
open HeckeColengthPackedMinor (width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (a : Family n)

def drawings := diagramPolynomials a.diagram a.marking a.count a.size

def stride := directionStride a.rank (TerminalSourceFamilyTable.horizon a.shape)

theorem marking_valid (valid : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] markedRowsValid a.diagram a.marking a.count a.size :=
  raw_fibre_marking_valid _ _ _ _ (valid_fibre_coverage _ _ _ _ _ _ valid)

theorem sample_products (p F S J u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] a.valid)
    (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F)
    (cap : Γ ⊢[PRAAx] le (pw p J * pw a.radix a.stride) F) :
    let H := rowOrder p u R i
    Γ ⊢[PRAAx] a.rowSample p F S J u R i ≐
      rowProducts p F S H J (rowWeights p H u R a.size) a.drawings a.radix a.count a.size :=
  marked_row_products p F S _ J a.extent a.diagram a.fibres a.shape a.rows a.level a.rank
    a.marking a.size hp h (a.marking_valid h) a.extent_bound fit cap _

end Family

namespace FrameData

variable (a : FrameData n)

def coversLabels := le a.family.stride (a.Q*directionStride a.m a.N)

theorem label_capacity (h : Γ ⊢[PRAAx] a.coversLabels) :
    Γ ⊢[PRAAx] le (pw a.p a.J * pw a.family.radix a.family.stride) a.degree :=
  le_trans (mul_le_mul_left _ (pw_le_pw_exp (Common.one_le_succ _) h)) a.direction_bound

def products (u R i : PTm n) :=
  let H := rowOrder a.p u R i
  let f := a.family
  changedRows a.p a.degree a.S H a.J (rowWeights a.p H u R f.size) f.drawings f.radix
    f.count f.size (a.determinant H)

theorem changed_products (u R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (h : Γ ⊢[PRAAx] a.family.valid)
    (cap : Γ ⊢[PRAAx] a.coversLabels) :
    Γ ⊢[PRAAx] a.changed u R i ≐ a.products u R i := by
  have eq := a.family.sample_products a.p a.degree a.S a.J u R i hp h (le_add_right _ _) (a.label_capacity cap)
  exact (product_congr _ _ _ (.eqRefl _) eq).eqTrans
    (change_row_products a.p _ _ _ _ _ _ _ _ _ _ hp (a.positive hp))

end FrameData

#print axioms Family.marking_valid
#print axioms Family.sample_products
#print axioms FrameData.label_capacity
#print axioms FrameData.changed_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
