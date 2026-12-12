import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryGuards

/-! At every rank the native box estimate now concerns the
ordinary binary lattice. Its field, discriminant, reference
matrices and Gram witnesses are all fixed programs. -/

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

open SpreadNeighborOrdinaryBlock (primal)

def binaryRows (A : Program) (S seed : PTm 1) (X F G : PTm 2) (B : Structure)
    (E radius K : PTm 1) (x Δ a k s : PTm n) :=
  let Z := binary S X
  let U := binaryProgram A
  let T := U.ordinaryTableAt Z (succ two) primal seed
  let J := (U.marked Z).compiledProgram Z (succ two) primal seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let p := inst1 S (pairT i (Syn.shift x))
    Primes.prime p ⋏ lt (num 9239) p ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      nativePayment T Z.measured.compiled B radius K i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem native_of_binary (A : Program) (S seed : PTm 1) (X F G : PTm 2) (B : Structure)
    (E radius K : PTm 1) (x Δ a k s : PTm n)
    (h : Γ ⊢[PRAAx] binaryRows A S seed X F G B E radius K x Δ a k s) :
    Γ ⊢[PRAAx] nativeRows (binaryProgram A) (binary S X) B (succ two) primal seed F G E radius K
      x Δ a k s := by
  refine .allI (.impI ?_)
  ipra_obtain ⟨hp,large,maps,pay⟩ := h.allOpen.wk.impE Prf.hyp0
  have g := binary_guards S X (Syn.shift x) _ hp large
  exact .andI hp (.andI g.andE₁ (.andI g.andE₂ (.andI maps pay)))

#print axioms native_of_binary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
