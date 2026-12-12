import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryDiscriminant

/-! For one place the existing wide-rank condition more than
covers the nine probes. Every split prime above the fixed
discriminant is large enough and avoids the computed determinant.
The unscaled trace target at that prime is 2p². -/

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
open SpreadLinkRatio (wide lifts)
open SpreadLinkConditions (tests)
open SpreadNeighborDeterminantScaling (natural_mul)

theorem binary_rank {b q r N k ρ w u H P Q : PTm n}
    (arith : Γ ⊢[PRAAx] tests b q r N k one ρ w u H P Q) :
    Γ ⊢[PRAAx] le (width one) (succ k) := by
  have h := arith.andE₁.andE₂.andE₂.andE₁
  unfold wide lifts at h
  unfold width
  ipra_le! with [h]

theorem binary_guards (S : PTm 1) (X : PTm 2) (x p : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (large : Γ ⊢[PRAAx] lt (num 9239) p) :
    let Z := binary S X
    Γ ⊢[PRAAx] le (succ (num 4*inst1 Z.places x)) p ⋏
      neg (rem (inst1 Z.measured.discriminant x) p ≐ zero) := by
  dsimp only
  rw [places_at]
  refine .andI (by ipra_le! with [large]) ?_
  ipra_rw [binary_disc,Euler.rem_small hp.andE₁ large]
  exact Order.ne_symm (Common.ne_of_lt (by ipra_le!))

theorem binary_target (S : PTm 1) (X : PTm 2) (j t i x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x))) :
    let Z := binary S X
    let p := inst1 S (pairT i x)
    Γ ⊢[PRAAx] inst2 Z.normTargets j (pairT t (pairT (succ i) x)) ≐ signed (two*p*p) zero :=
  ((binary S X).norm_at _ _ _).eqTrans (((binary S X).norm_square i j x hp).eqTrans
    ((qmul_congr (.eqRefl _) (binary_unit S X j x)).eqTrans
      ((natural_mul _ _).eqTrans (signed_congr_parts (by dsimp only [binary]; ipra_ring) (.eqRefl _)))))

#print axioms binary_rank
#print axioms binary_guards
#print axioms binary_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
