import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFit

/-! A selected subset of the compact representatives suffices
if its weighted count reaches the full comparison threshold.
The denominator and the numerical error are unchanged. -/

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

def partialPayment (A : Program) (Z : Family) (B : Structure) (radius K : PTm 1) (keep : PTm 2)
    (i x Δ a : PTm n) :=
  SpreadNeighborSeries.Family.Regular.comparison B (size A) (degree A) K (prime Z)
    A.compact (selected A Z B radius keep) i x Δ a (pairT zero (pairT (succ i) x))

theorem partial_density (A : Program) (Z : Family) (B : Structure) (radius K : PTm 1) (keep : PTm 2)
    (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (i x Δ a : PTm n)
    (hF : Γ ⊢[PRAAx] inst1 A.params.forms (pairT (succ i) x) ≐ inst1 Z.places x)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Z.split (pairT i x)))
    (hd : Γ ⊢[PRAAx] le one Δ)
    (rank : Γ ⊢[PRAAx] le (width (inst1 Z.places x)) (succ i))
    (h : Γ ⊢[PRAAx] supports A Z B keep (pairT (succ i) x))
    (pay : Γ ⊢[PRAAx] partialPayment A Z B radius K keep i x Δ a) :
    Γ ⊢[PRAAx] density A.compact (A.storedCount radius) (inst1 Z.split (pairT i x))
      i (inst1 Z.places x) x Δ a := by
  have fit := fits_at A Z zero i x hs hF pos rank
  have v := SpreadNeighborSeries.Family.Regular.density B (size A) (degree A) K (prime Z)
    A.compact (selected A Z B radius keep) i x Δ a _ hd fit pay
  have u := transport (actual_prime Z zero i x hp) ((degree_at A zero _).eqTrans hF) v
  have q := selected_credit A Z B radius keep hf hv hs _ (A.positive_size Z hs i x pos) h
  exact le_trans u (mul_le_mul_right _ (pw_le_pw (num 4) (mul_le_mul_right _
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_left two q))))))

#print axioms partial_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
