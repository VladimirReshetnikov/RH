import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassCredit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFit

/-! Evaluate the explicit debit at the same rank and parameters
as the compact quotient. The numerical comparison contains
the full weighted count. Its zero index is just a common
point at which to read the dimension, degree and prime. -/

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

open SpreadNeighborSeries.Rank (width)
open SpreadNeighborShellSampling (density)

def payment (A : Program) (Z : Family) (B : Structure) (radius K : PTm 1)
    (i x Δ a : PTm n) :=
  SpreadNeighborSeries.Family.Regular.comparison B (size A) (degree A) K (prime Z)
    A.compact (count A Z B radius) i x Δ a (pairT zero (pairT (succ i) x))

theorem density_at (A : Program) (Z : Family) (B : Structure) (radius K : PTm 1)
    (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (i x Δ a : PTm n)
    (hF : Γ ⊢[PRAAx] inst1 A.params.forms (pairT (succ i) x) ≐ inst1 Z.places x)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Z.split (pairT i x)))
    (hd : Γ ⊢[PRAAx] le one Δ)
    (rank : Γ ⊢[PRAAx] le (width (inst1 Z.places x)) (succ i))
    (h : Γ ⊢[PRAAx] alignedClasses A Z B (pairT (succ i) x))
    (pay : Γ ⊢[PRAAx] payment A Z B radius K i x Δ a) :
    Γ ⊢[PRAAx] density A.compact (A.storedCount radius) (inst1 Z.split (pairT i x))
      i (inst1 Z.places x) x Δ a := by
  have fit := fits_at A Z zero i x hs hF pos rank
  have v := SpreadNeighborSeries.Family.Regular.density B (size A) (degree A) K (prime Z)
    A.compact (count A Z B radius) i x Δ a _ hd fit pay
  have u := transport (actual_prime Z zero i x hp) ((degree_at A zero _).eqTrans hF) v
  exact stored_density A Z B radius hf hv hs _ _ _ _ _ _ pos h u

#print axioms density_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
