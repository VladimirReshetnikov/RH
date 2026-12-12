import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeCount

/-! Only the auxiliary Fourier debit uses the regular system.
The weighted count in the numerator uses each representative's
own transformed tuple, including its full reference diagonal.
The comparison between this count and the main term is explicit. -/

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

open SpreadMassOrbit (mass)
open SpreadNeighborShellSampling (credit credit_at density)
open SpreadNeighborSeries.Rank (width)

theorem native_credit (A : Program) (Z : Family) (radius : PTm 1)
    (hf : A.base.forms = Z.generated.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (i x : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size (pairT i x))) :
    let W := A.compact.weights
    let y := pairT i x
    let N := inst1 A.compact.counts y
    Γ ⊢[PRAAx] mass (credit W (A.storedCount radius)) N y ≐
      mass (credit W (nativeCount A Z radius)) N y := by
  dsimp only [mass]
  apply sum_congr_bounded
  ipra_enter [_ht] with [hd] using [subst_inst1]
  rw [credit_at,credit_at]
  exact congrMul (.eqRefl _) (native_count A Z radius hf hv hs _ _ _ hd)

def nativePayment (A : Program) (Z : Family) (B : Structure) (radius K : PTm 1)
    (i x Δ a : PTm n) :=
  SpreadNeighborSeries.Family.Regular.comparison B (size A) (degree A) K (prime Z)
    A.compact (nativeCount A Z radius) i x Δ a (pairT zero (pairT (succ i) x))

theorem native_density (A : Program) (Z : Family) (B : Structure) (radius K : PTm 1)
    (hf : A.base.forms = Z.generated.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (i x Δ a : PTm n)
    (hF : Γ ⊢[PRAAx] inst1 A.params.forms (pairT (succ i) x) ≐ inst1 Z.places x)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Z.split (pairT i x)))
    (hd : Γ ⊢[PRAAx] le one Δ)
    (rank : Γ ⊢[PRAAx] le (width (inst1 Z.places x)) (succ i))
    (pay : Γ ⊢[PRAAx] nativePayment A Z B radius K i x Δ a) :
    Γ ⊢[PRAAx] density A.compact (A.storedCount radius) (inst1 Z.split (pairT i x))
      i (inst1 Z.places x) x Δ a := by
  have fit := fits_at A Z zero i x hs hF pos rank
  have v := SpreadNeighborSeries.Family.Regular.density B (size A) (degree A) K (prime Z)
    A.compact (nativeCount A Z radius) i x Δ a _ hd fit pay
  have u := transport (actual_prime Z zero i x hp) ((degree_at A zero _).eqTrans hF) v
  have e := native_credit A Z radius hf hv hs _ _ (A.positive_size Z hs i x pos)
  dsimp only [density]
  ipra_rw [e] using [SpreadMassFormula.subst_lower]
  exact u

#print axioms native_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
