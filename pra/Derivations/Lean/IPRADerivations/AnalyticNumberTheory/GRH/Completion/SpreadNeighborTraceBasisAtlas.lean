import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisCharge

/-! Install the regular trace equations as the marks of an
atlas. Its forward lookup only needs the trace pairing's
determinant. Coverage at exactly the regular dimension uses
a Gram presentation of that same small matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 96000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianScalarDeterminant (scalarDet)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixTrace (same)
open SpreadNeighborGramFrame (frame subst_frame)
open SpreadNeighborMetricProgram (partners)
open SpreadNeighborSeries.Family.Regular (targets fits)
open GaussianPositiveRealArithmetic (numerator)
open SpreadNeighborGramPrice (cost paid)
open SpreadNeighborSquareShell (shell)
open SpreadNeighborShellProgram (Parameters parameters marks vectors)
open SpreadNeighborColumn (canonical)
open SpreadNeighborShellList (position)

def source (Q : Parameters) (P : PTm 1) : Parameters := {Q with targets := targets P}

def traces (A : Structure) (w : PTm 2) (D F : PTm 1) :=
  formRows (forms A D F) (matrixProgram A w F) D F

def atlas (A : Structure) (w : PTm 2) (Q : Parameters) (F P : PTm 1) :=
  changed (source Q P) (matrixProgram A w F) F

variable {F D P dim : PTm 1} {Q : Parameters} {x t H b C R X r : PTm n}

theorem returned (A : Structure) (w : PTm 2)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (h : Γ ⊢[PRAAx] fits D F (pairT t x))
    (det : Γ ⊢[PRAAx] scalarDet (matrixAt A w (inst1 F (pairT t x)) (pairT t x))
      (inst1 F (pairT t x)) ≐ signed R zero)
    (hr : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt r (inst2 (marks (atlas A w Q F P) (traces A w D F) dim) t x)) :
    let z := pairT t x
    Γ ⊢[PRAAx] shell (forms A D F) (targets P) (inst1 F z) (inst1 D z)
      (inst2 (vectors (atlas A w Q F P) (traces A w D F) dim) r z) z := by
  have g := SpreadNeighborSeries.Family.Regular.system A D F P _
    (SpreadNeighborSeries.Family.Regular.positive h)
  refine coefficient_of_mark (P := source Q P) (W := matrixProgram A w F) a g ?_ hr hi
  rw [program_at]
  exact det

theorem covered (A : Structure) (w : PTm 2)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (h : Γ ⊢[PRAAx] inst1 D (pairT t x) ≐ initial F (pairT t x))
    (hf : Γ ⊢[PRAAx] le one (inst1 F (pairT t x)))
    (g : Γ ⊢[PRAAx] same (matrixAt A w (inst1 F (pairT t x)) (pairT t x))
      (gram H b (inst1 F (pairT t x))) (inst1 F (pairT t x)) (inst1 F (pairT t x)))
    (det : Γ ⊢[PRAAx] scalarDet (matrixAt A w (inst1 F (pairT t x)) (pairT t x))
      (inst1 F (pairT t x)) ≐ signed R zero)
    (hr : Γ ⊢[PRAAx] le one R)
    (c : Γ ⊢[PRAAx] le (charge A w F P H b R (pairT t x)) C)
    (s : Γ ⊢[PRAAx] shell (forms A D F) (targets P)
      (inst1 F (pairT t x)) (inst1 D (pairT t x)) X (pairT t x)) :
    let z := pairT t x
    let B := atlas A w Q F P
    let S := traces A w D F
    let k := position S B.targets (inst1 F z) (inst1 D z) X z
    Γ ⊢[PRAAx] lt k (inst2 (marks B S dim) t x) ⋏
      inst2 (vectors B S dim) k z ≐ canonical X (inst1 D z) := by
  have fit : Γ ⊢[PRAAx] fits D F (pairT t x) := .andI hf (room h)
  have hd := SpreadNeighborSeries.Family.Regular.positive fit
  exact mark_of_coefficient (P := source Q P) (W := matrixProgram A w F) a hf hd
    (funded A w h hf g det hr c) (le_trans (le_add_left _ _) c) s

#print axioms returned
#print axioms covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
