import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingTargets

/-! The centered box is read at a compact class and its
original rank datum. The prime parameter reads the previous
rank, exactly as in the stored atlas. -/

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

open SpreadNeighborRankWeights.Program (previous previous_at)
open SpreadNeighborTraceFamily.Family (subst_diagonal subst_normAt)

def size (A : Program) := lift A.base.size
def degree (A : Program) := lift A.params.forms
def prime (Z : Family) : PTm 1 :=
  succ (pred (inst1 Z.split (inst1 previous (sndT (var 0)))))

theorem size_at (A : Program) (t y : PTm n) :
    Γ ⊢[PRAAx] inst1 (size A) (pairT t y) ≐ inst1 A.base.size y :=
  lifted_at _ _ _

theorem degree_at (A : Program) (t y : PTm n) :
    Γ ⊢[PRAAx] inst1 (degree A) (pairT t y) ≐ inst1 A.params.forms y :=
  lifted_at _ _ _

theorem prime_at (Z : Family) (t y : PTm n) :
    Γ ⊢[PRAAx] inst1 (prime Z) (pairT t y) ≐ succ (pred (inst1 Z.split (inst1 previous y))) := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT t y] (prime Z) ≐ _
  simp only [prime,PTm.subst_succ,PTm.subst_pred,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_inst1]

theorem square_at (Z : Family) (t y : PTm n) :
    let p := inst1 (prime Z) (pairT t y)
    Γ ⊢[PRAAx] p*p ≐ Z.price y :=
  congrMul (prime_at Z _ _) (prime_at Z _ _)

theorem actual_prime (Z : Family) (t i x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Z.split (pairT i x))) :
    Γ ⊢[PRAAx] inst1 (prime Z) (pairT t (pairT (succ i) x)) ≐ inst1 Z.split (pairT i x) := by
  refine (prime_at _ _ _).eqTrans ?_
  ipra_rw [previous_at] using [subst_inst1]
  exact (Common.pos_of_two_le hp.andE₁).eqSymm

theorem norm (A : Program) (Z : Family) (B : Structure) (j t y : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (inst1 A.params.forms y))
    (unitRow : Γ ⊢[PRAAx] cell (traceMatrix B (degree A) (pairT t y)) j zero ≐
      Z.diagonal j (sndT y)) :
    Γ ⊢[PRAAx] inst2 (traceTargets B (degree A) (prime Z)) j (pairT t y) ≐
      inst2 Z.normTargets j (pairT t y) :=
  (trace_targets _ _ _ _ _ (lt_congr (.eqRefl _) (degree_at _ _ _).eqSymm hj)).eqTrans
    ((qmul_congr (signed_congr_parts (square_at Z t y) (.eqRefl _)) unitRow).eqTrans
      (Z.norm_at _ _ _).eqSymm)

#print axioms actual_prime
#print axioms norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
