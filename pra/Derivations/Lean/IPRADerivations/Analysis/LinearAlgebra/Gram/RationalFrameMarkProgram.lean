import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkBit

/-! # Compute the collision searches by filtering on three labels -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Representative)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula refineRows)

variable {C : FrameLattices} {K : PTm 2}

section CommonParameter

variable {Ξ : List (Fm PTm 1)} {T : Chart 1} {U : Representative 2}
variable {g u m N n b j f : PTm 1}

theorem collisionLabels_select
    (rows : Ξ ⊢[PRAAx] C.individualRows T U (C.selectMarks K g u m T U N n) N (var 0) b n j f) :
    Ξ ⊢[PRAAx] C.collisionLabels T U (C.selectMarks K g u m T U N n) N (var 0) b n j f :=
  collisionLabels_of_marks rows (markedRows_select _ _ _ _ _ _ _ _ _)

theorem keyed_select
    (rows : Ξ ⊢[PRAAx] C.individualRows T U (C.selectMarks K g u m T U N n) N (var 0) b n j f)
    (orders : Ξ ⊢[PRAAx] C.orderedRows T U (C.selectMarks K g u m T U N n) N (var 0) b n j f) :
    Ξ ⊢[PRAAx] C.keyedChecks T U (C.selectMarks K g u m T U N n) N (var 0) b n j f :=
  keyed_of_comparisons rows (collisionLabels_select rows) orders

#print axioms collisionLabels_select
#print axioms keyed_select

end CommonParameter

variable {q : ℕ} {Γ : List (Fm PTm q)} {T : Chart q} {U : Representative (q+1)}
variable {g u m N x b n j f : PTm q}

/-- In an ambient context the two-argument test has to specialize to
the chart's candidate test at the actual list parameter. -/
theorem keyed_refine {A : BFm 2}
    (eq : (formula A).subst ![var 0,Syn.shift x] = formula (C.candidateMark g u m T U N x n))
    (rows : Γ ⊢[PRAAx] C.individualRows T U (refineRows K A) N x b n j f)
    (orders : Γ ⊢[PRAAx] C.orderedRows T U (refineRows K A) N x b n j f) :
    Γ ⊢[PRAAx] C.keyedChecks T U (refineRows K A) N x b n j f :=
  keyed_of_marks rows (markedRows_refine eq) orders

#print axioms keyed_refine

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
