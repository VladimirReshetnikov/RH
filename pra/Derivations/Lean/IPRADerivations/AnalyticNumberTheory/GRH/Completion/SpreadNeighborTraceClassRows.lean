import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryRows

/-! Use the coefficient comparison for every successive rank in
the ordinary dimension argument. The only local inputs other
than the classes and their comparison are the same split maps
and good primes as in the original box criterion. -/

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

open SpreadNeighborSeries.Rank (width subst_width)

def payments (A : Program) (Z : Family) (B : Structure) (R P seed : PTm 1) (F G : PTm 2)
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
      alignedClasses T Y B (pairT (succ i) (Syn.shift x)) ⋏
      payment T Y B radius K i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem channel (A : Program) (Z : Family) (R P seed : PTm 1)
    (eq : A.params.forms = Z.places) (i x : PTm n)
    (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x)) :
    Γ ⊢[PRAAx] inst1 (A.ordinaryTableAt Z R P seed).params.forms (pairT i x) ≐ inst1 Z.places x := by
  refine ((A.marked Z).channels_at i x).eqTrans ?_
  change Γ ⊢[PRAAx] succ (pred (inst1 A.params.forms x)) ≐ _
  rw [eq]
  apply Prf.eqSymm
  ipra_pos [hf]

theorem box_of_payments (A : Program) (Z : Family) (B : Structure) (R P seed : PTm 1) (F G : PTm 2)
    (E radius K : PTm 1) (x Δ a k s : PTm n) (eq : A.params.forms = Z.places)
    (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (hd : Γ ⊢[PRAAx] le one Δ)
    (rank : Γ ⊢[PRAAx] le (width (inst1 Z.places x)) (succ k))
    (h : Γ ⊢[PRAAx] payments A Z B R P seed F G E radius K x Δ a k s) :
    Γ ⊢[PRAAx] (A.marked Z).boxRows Z R P seed F G E radius x Δ a k s := by
  let T := A.ordinaryTableAt Z R P seed
  let Y := Z.measured.compiled.generated
  ipra_enter [hj] with [hf,hd,rank] using [subst_width,subst_inst1]
  ipra_obtain ⟨hp,room,good,maps,align,b⟩ := h.allOpen.wk.impE hj
  have r := le_trans rank (Common.succ_le_succ (le_add_right (Syn.shift k) (var 0)))
  have f := channel A Z R P seed eq (succ (Syn.shift k+var 0)) (Syn.shift x) hf
  have v := density_at T Y B radius K rfl rfl rfl (Syn.shift k+var 0) (Syn.shift x) _ _ f hf hp hd r align b
  exact .andI hp (.andI room (.andI good (.andI maps v)))

#print axioms box_of_payments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
