import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryBlock

/-! The one-place family uses the integral binary block and the
fixed three-row Gram frame. Only the split primes and the raw
program for bases vary. The supplied ordinary field is unused
because the actual equations are generated from the bases. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborOrdinaryBlock (block subst_block block00 primal subst_primal block_gram)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadOrthogonalProjector (gram subst_gram)

def binary (S : PTm 1) (X : PTm 2) : Family where
  places := one
  split := S
  discriminant := num 9239
  reference := block
  ordinary := zero
  bases := X

def binaryProgram (A : Program) : Program :=
  {A with params := {A.params with forms := one}}

theorem places_at (S : PTm 1) (X : PTm 2) (x : PTm n) :
    inst1 (binary S X).places x = one := by simp [inst1,binary]

theorem width_at (S : PTm 1) (X : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] (binary S X).width x ≐ two := by
  unfold SpreadNeighborTraceFamily.Family.width
  rw [places_at]
  exact Common.mul_one_right _

theorem reference_at (S : PTm 1) (X : PTm 2) (j x : PTm n) :
    inst2 (binary S X).reference j x = block := by
  change Syn.subst ![j,x] block = _
  rw [subst_block]

theorem binary_integral (S : PTm 1) (X : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] integral (inst2 (binary S X).reference zero x) ((binary S X).width x) := by
  rw [reference_at]
  ipra_rw [width_at] using [subst_integral]
  exact block_integral

theorem binary_gram (S : PTm 1) (X : PTm 2) (x : PTm n) :
    let Z := binary S X
    let m := Z.width x
    Γ ⊢[PRAAx] same (inst2 Z.reference zero x) (gram (inst1 primal x) (inst1 (succ two) x) m) m m := by
  dsimp only
  rw [reference_at]
  have g : inst1 primal x = primal := by simp only [inst1,subst_primal]
  have b : inst1 (succ two) x = succ two := by simp [inst1]
  rw [g,b]
  ipra_rw [width_at] using [subst_same,subst_gram]
  exact block_gram

theorem binary_unit (S : PTm 1) (X : PTm 2) (j x : PTm n) :
    Γ ⊢[PRAAx] (binary S X).diagonal j x ≐ signed two zero := by
  unfold SpreadNeighborTraceFamily.Family.diagonal
  rw [reference_at]
  exact block00.eqTrans (natural_signed _)

#print axioms binary_integral
#print axioms binary_gram
#print axioms binary_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
