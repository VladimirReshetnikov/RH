import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassIsometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTransitionFamily

/-! # One local test for each class moved by a generator

The table of geometric data fixes the destination of every source
class. At a prime, only the fibre and determinant products at that
destination need to be tested. All other blocks vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockProjection (offColumn_at)
open RationalDeterminantFamily (transportInputs subst_transportInputs)
open RationalFillingAction (integralInputs product inverse subst_integralInputs subst_product subst_inverse)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalSourceFamilyTable (columns subst_columns)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localStep (p S q c C T m N K i j : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  let data := cell K i j
  let Y := byColour S (fstT data)
  integralInputs p D (product D (product D (entry C i) Y d) (inverse D (entry C j) d) d) d ⋏
    transportInputs p (entry T i) (sndT data) (entry T j) m N

def supportedTests (p S q c C T m N r tags K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    localStep (Syn.shift p) (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift C) (Syn.shift T)
      (Syn.shift m) (Syn.shift N) (Syn.shift K) (entry (Syn.shift tags) (var 0)) (var 0))

ipra_subst localStep [subst_cellDiagram,subst_columns,subst_cell,subst_byColour,subst_integralInputs,
  subst_product,subst_inverse,subst_entry,subst_transportInputs]
ipra_subst supportedTests [Syn.subst_shift,Syn.shift_subst,subst_localStep,subst_entry]

variable {p S q c C T m N r V tags K i j : PTm n}

theorem supported_at (h : Γ ⊢[PRAAx] supportedTests p S q c C T m N r tags K)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] localStep p S q c C T m N K (entry tags j) j := by
  ipra_elim h at j with [hj] using [supportedTests,subst_localStep,subst_entry]

theorem step_of_supported (g : Γ ⊢[PRAAx] classPermutation S q c m N r V tags K)
    (h : Γ ⊢[PRAAx] supportedTests p S q c C T m N r tags K)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] stepAt p S q c C T m N V K i j := by
  have col := class_column_at g hj
  have test := supported_at h hj
  ipra_cases (eq_or_ne i (entry tags j)) as [e,ne] with [hi,col,test]
  · ipra_rw [e] using [subst_stepAt]
    exact .orI₂ (.andI col.andE₂.andE₂.andE₁ test)
  · exact .orI₁ (offColumn_at col.andE₂.andE₁ hi ne)

theorem table_of_supported (g : Γ ⊢[PRAAx] classPermutation S q c m N r V tags K)
    (h : Γ ⊢[PRAAx] supportedTests p S q c C T m N r tags K) :
    Γ ⊢[PRAAx] transitionTable p S q c C T m N r V K := by
  unfold transitionTable
  ipra_enter [hi,hj] with [g,h] using [subst_classPermutation,subst_supportedTests,subst_stepAt]
  exact step_of_supported g h hi hj

#print axioms table_of_supported

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
