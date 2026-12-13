import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAdvance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! Test the original table on the mesh chosen with an advance
inverse bound. Its shape is automatic. One nonzero row minor
suffices, and only the conjugate table needs a comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianScalarDeterminant (scalarDet)
open TerminalFillingMinorAction (selectionIn)
open TerminalRowMinor (rowMinor)
open TerminalReferenceGram (rank_of_minor reference_shape)
open TerminalGeneratorFilling (filling)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r K J V u i : PTm 1)

def referenceAt := rightAt (compile a L r u) r i

def independentAt :=
  rank (referenceAt a L r u i) (a.rows*a.classes) a.columns ≐ a.columns

def minorAt (P : PTm 1) :=
  selectionIn P a.columns (a.rows*a.classes) ⋏
  neg (scalarDet (rowMinor (referenceAt a L r u i) P a.columns) a.columns ≐ qzero)

theorem independent_of_minor (P : PTm 1) (p : Γ ⊢[PRAAx] minorAt a L r u i P) :
    Γ ⊢[PRAAx] independentAt a L r u i :=
  rank_of_minor _ _ _ _ (reference_shape _ _ _ _ _ _ _ _ _ _ _) p.andE₁ p.andE₂

def comparisonAt :=
  le (heightAt a L r (referenceAt a L r u i)) V ⋏
  discrepancy (compile a L r u) r i J (precisionFor a L K J V)

theorem floor_at_right (ha : Γ ⊢[PRAAx] admissible a)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hu : Γ ⊢[PRAAx] le (advanceGrid a L K J V) u)
    (rank : Γ ⊢[PRAAx] independentAt a L r u i)
    (p : Γ ⊢[PRAAx] comparisonAt a L r K J V u i) :
    Γ ⊢[PRAAx] testAt a L r (referenceAt a L r u i) K J u i := by
  let Y := referenceAt a L r u i
  have d := advance a L r K J V Y p.andE₁
  have h : Γ ⊢[PRAAx] le one (resolutionAt a L r Y K J) :=
    le_trans (Common.one_le_succ _) (le_add_right _ _)
  exact floor_at_label a L r Y K J u i ha hb hx hr hf hi (le_trans d.andE₁ hu)
    (reference_shape _ _ _ _ _ _ _ _ _ _ _) rank (paired_fit _ _ _ _ h d.andE₂ p.andE₂)

#print axioms independent_of_minor
#print axioms floor_at_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
