import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingRecovery

/-! Pass from coefficient solutions into the installed trace atlas.
For positive determinant the list also returns coefficient
solutions. No enumeration of the entire observation matrix
is needed when the positive trace is its zeroth row. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell component)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborTraceForm (pull subst_pull)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborShellProgram (Parameters parameters marks vectors returned)
open SpreadNeighborGramFrame (frame)
open SpreadNeighborColumn (canonical)
open SpreadNeighborShellList (position)
open GaussianScalarDeterminant (scalarDet)
open SourceCoefficientReductionSignedScalar (signed)
open GaussianPositiveRealArithmetic (numerator)
open SpreadNeighborBox (system)

def changed (P : Parameters) (W F : PTm 1) : Parameters :=
  {P with targets := targetRows P.targets W F}

theorem coefficient_of_mark {T : PTm 2} {P : Parameters} {W D F dim : PTm 1}
    {C R t x r : PTm n}
    (a : Γ ⊢[PRAAx] parameters P dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (s : Γ ⊢[PRAAx] system T P.targets (inst1 F (pairT t x)) (inst1 D (pairT t x)) (pairT t x))
    (u : Γ ⊢[PRAAx] scalarDet (inst1 W (pairT t x)) (inst1 F (pairT t x)) ≐ signed R zero)
    (hr : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt r (inst2 (marks (changed P W F) (formRows T W D F) dim) t x)) :
    let z := pairT t x
    Γ ⊢[PRAAx] shell T P.targets (inst1 F z) (inst1 D z)
      (inst2 (vectors (changed P W F) (formRows T W D F) dim) r z) z :=
  from_positive_det s u hr (returned (P := changed P W F) a hi)

theorem mark_of_coefficient {T : PTm 2} {P : Parameters} {W D F dim : PTm 1}
    {C t x X H U L : PTm n}
    (a : Γ ⊢[PRAAx] parameters P dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (hf : Γ ⊢[PRAAx] lt zero (inst1 F (pairT t x))) (hd : Γ ⊢[PRAAx] lt zero (inst1 D (pairT t x)))
    (g : Γ ⊢[PRAAx] frame (rowMatrix T W zero (inst1 D (pairT t x)) (inst1 F (pairT t x))
      (pairT t x)) H U L (inst1 D (pairT t x)) C)
    (p : Γ ⊢[PRAAx] le (numerator (fstT (inst2 (targetRows P.targets W F) zero (pairT t x)))) C)
    (h : Γ ⊢[PRAAx] shell T P.targets (inst1 F (pairT t x)) (inst1 D (pairT t x)) X (pairT t x)) :
    let z := pairT t x
    let B := changed P W F
    let S := formRows T W D F
    let r := position S B.targets (inst1 F z) (inst1 D z) X z
    Γ ⊢[PRAAx] lt r (inst2 (marks B S dim) t x) ⋏
      inst2 (vectors B S dim) r z ≐ canonical X (inst1 D z) := by
  have v := to_trace W hd h
  have e := form_rows_at (Γ := Γ) T W D F zero (pairT t x)
  ipra_rw [e.eqSymm] at g using [SpreadNeighborGramFrame.subst_frame]
  exact SpreadNeighborShellProgram.covered (P := changed P W F) a hf hd g
    (SpreadNeighborGramPrice.upper (SpreadNeighborMetricProgram.target_positive hf hd g.andE₁ v) p) v

#print axioms coefficient_of_mark
#print axioms mark_of_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
