import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisMeasured

/-! Inject a decoded family of coefficient solutions into the
actual trace marks. The rank is computed by the ordinary
filtered shell list. No bounds on trial vectors are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 100000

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

open SpreadNeighborShellSampling (assign decode tests assign_at decode_at)
open SpreadNeighborShellProgram (subst_parameters)
open SpreadNeighborShellList (subst_position)
open SpreadNeighborColumn (subst_canonical)
open SpreadNeighborSquareShell (subst_shell)
open SpreadResidueInjection (count_lower)

variable {F D P dim : PTm 1} {Q : Parameters} {x t H b C X r : PTm n}

theorem assigned (A : Structure) (U : PTm 2)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x) :
    let z := pairT t x
    let B := atlas A (functional A F) Q F P
    let S := traces A (functional A F) D F
    Γ ⊢[PRAAx] inst2 (assign B S U dim) r z ≐
      position S B.targets (inst1 F z) (inst1 D z) (inst2 U r z) z := by
  dsimp only
  refine (assign_at _ _ _ _ _ _ _).eqTrans ?_
  change Γ ⊢[PRAAx] position _ _ (inst1 Q.forms x) (inst1 dim x) _ _ ≐ _
  ipra_rw [a.andE₁,a.andE₂.andE₁] using [subst_position]

theorem sampled (A : Structure) (U V : PTm 2) (q : PTm n)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (h : Γ ⊢[PRAAx] ready A D F P H b C (pairT t x))
    (trials : Γ ⊢[PRAAx] tests (forms A D F) (targets P) U V
      (inst1 F (pairT t x)) (inst1 D (pairT t x)) q (pairT t x)) :
    let B := atlas A (functional A F) Q F P
    let S := traces A (functional A F) D F
    Γ ⊢[PRAAx] le q (inst2 (marks B S dim) t x) := by
  intro B S
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower (assign B S U dim) (decode B S V dim) one q _ (pairT t x) zero one ?_)
  ipra_enter [hj] with [a,h] using [subst_parameters,subst_ready,subst_inst1]
  have g := trials.allOpen.wk.impE hj
  simp only [Syn.shift,subst_inst1,subst_pairT] at g
  have c := encoded A a h g.andE₁
  have e := assigned (P := P) (r := var 0) A U a
  refine .andI (lt_congr e.eqSymm (.eqRefl _) c.andE₁) (.andI ?_ (by simp [inst2]; exact le_refl _))
  refine (decode_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ g.andE₂)
  exact congrInst2 _ ((congrInst2 _ e (.eqRefl _)).eqTrans c.andE₂) (.eqRefl _)

#print axioms sampled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
