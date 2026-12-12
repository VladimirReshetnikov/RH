import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPresentation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassRows

/-! Use a single coefficient presentation at each compact
representative in the actual marked dimension estimate.
No presentations of the full trace rows are needed. -/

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

def geometric (A : Program) (Z : Family) (B : Structure) (R P seed : PTm 1) (F G C : PTm 2)
    (E radius K : PTm 1) (x Δ a k s : PTm n) :=
  let T := A.ordinaryTableAt Z R P seed
  let Y := Z.measured.compiled.generated
  let J := (A.marked Z).compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let p := inst1 Z.split (pairT i (Syn.shift x))
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.measured.discriminant (Syn.shift x)) p ≐ zero) ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      presented T Z.measured.compiled C B (succ i) (Syn.shift x) ⋏
      payment T Y B radius K i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))


theorem payments_of_geometry (A : Program) (Z : Family) (B : Structure) (R P seed : PTm 1)
    (F G C : PTm 2) (E radius K : PTm 1) (x Δ a k s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (h : Γ ⊢[PRAAx] geometric A Z B R P seed F G C E radius K x Δ a k s) :
    Γ ⊢[PRAAx] payments A Z B R P seed F G E radius K x Δ a k s := by
  let T := A.ordinaryTableAt Z R P seed
  ipra_enter [hj] with [hf] using [subst_inst1]
  ipra_obtain ⟨hp,room,good,maps,rep,b⟩ := h.allOpen.wk.impE hj
  have align := aligned_classes T Z.measured.compiled C B rfl (succ (Syn.shift k+var 0))
    (Syn.shift x) (Common.one_le_mul _ _ Common.one_le_two hf) rep
  exact .andI hp (.andI room (.andI good (.andI maps (.andI align b))))

#print axioms payments_of_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
