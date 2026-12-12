import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisNorm

/-! The unscaled regular shell at the full regular dimension.
The remaining small tests are a Gram representation, positive
computed discriminant and the explicit cap on the list. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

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

open SpreadNeighborMetricProgram (subst_partners)
open SpreadNeighborGramPrice (subst_cost)
open SpreadOrthogonalProjector (subst_gram)

def amount (A : Structure) (F P : PTm 1) (H b z : PTm n) :=
  let f := inst1 F z
  let U := partners H b (traceMatrix A F z) f (discriminant A F z)
  cost (gram U b f) f + f*(inst1 P z*inst1 P z)

def ready (A : Structure) (D F P : PTm 1) (H b C z : PTm n) :=
  let f := inst1 F z
  (inst1 D z ≐ initial F z) ⋏ le one f ⋏
    same (traceMatrix A F z) (gram H b f) f f ⋏
    le one (discriminant A F z) ⋏ le (amount A F P H b z) C

ipra_subst amount [subst_cost,subst_gram,subst_partners,subst_traceMatrix,subst_discriminant,subst_inst1]
ipra_subst ready [subst_initial,SpreadMatrixTrace.subst_same,subst_gram,subst_traceMatrix,
  subst_discriminant,subst_amount,subst_inst1]

theorem amount_at (A : Structure) (F P : PTm 1) (H b z : PTm n) (hf : Γ ⊢[PRAAx] le one (inst1 F z)) :
    Γ ⊢[PRAAx] charge A (functional A F) F P H b (discriminant A F z) z ≐ amount A F P H b z :=
  congrAdd (.eqRefl _) (numerator_at A F P z hf)

variable {F D P dim : PTm 1} {Q : Parameters} {x t H b C X r : PTm n}

theorem decoded (A : Structure)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (h : Γ ⊢[PRAAx] ready A D F P H b C (pairT t x))
    (hi : Γ ⊢[PRAAx] lt r (inst2 (marks (atlas A (functional A F) Q F P)
      (traces A (functional A F) D F) dim) t x)) :
    let z := pairT t x
    let w := functional A F
    Γ ⊢[PRAAx] shell (forms A D F) (targets P) (inst1 F z) (inst1 D z)
      (inst2 (vectors (atlas A w Q F P) (traces A w D F) dim) r z) z :=
  returned A (functional A F) a (.andI h.andE₂.andE₁ (room h.andE₁))
    (determinant A F _ _ _ h.andE₂.andE₂.andE₁) h.andE₂.andE₂.andE₂.andE₁ hi

theorem encoded (A : Structure)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (h : Γ ⊢[PRAAx] ready A D F P H b C (pairT t x))
    (s : Γ ⊢[PRAAx] shell (forms A D F) (targets P)
      (inst1 F (pairT t x)) (inst1 D (pairT t x)) X (pairT t x)) :
    let z := pairT t x
    let B := atlas A (functional A F) Q F P
    let S := traces A (functional A F) D F
    let k := position S B.targets (inst1 F z) (inst1 D z) X z
    Γ ⊢[PRAAx] lt k (inst2 (marks B S dim) t x) ⋏
      inst2 (vectors B S dim) k z ≐ canonical X (inst1 D z) := by
  ipra_obtain ⟨d,hf,g,u,c⟩ := h
  exact covered A (functional A F) a d hf g (determinant A F _ _ _ g) u
    (le_congr (amount_at A F P _ _ _ hf).eqSymm (.eqRefl _) c) s

#print axioms decoded
#print axioms encoded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
