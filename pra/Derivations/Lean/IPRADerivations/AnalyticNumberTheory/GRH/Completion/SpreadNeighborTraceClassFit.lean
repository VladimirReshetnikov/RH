import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularDensity

/-! The two integer coordinates per place in each summand
give room for both blocks of the dual probes at rank 2f + 7.
This uses the actual dimension of the stored matrix. -/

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
open SpreadNeighborSeries.Family.Regular (fits)

theorem fits_at (A : Program) (Z : Family) (t i x : PTm n) (hs : A.base.size = Z.size)
    (hF : Γ ⊢[PRAAx] inst1 A.params.forms (pairT (succ i) x) ≐ inst1 Z.places x)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (rank : Γ ⊢[PRAAx] le (width (inst1 Z.places x)) (succ i)) :
    Γ ⊢[PRAAx] fits (size A) (degree A) (pairT t (pairT (succ i) x)) := by
  have hd := size_at A t (pairT (succ i) x) (Γ := Γ)
  rw [hs] at hd
  have hf := (degree_at A t _).eqTrans hF
  unfold fits
  dsimp only
  ipra_rw [hf,hd,Z.size_at] using [SpreadNeighborSeries.Family.Regular.subst_count]
  refine .andI pos ?_
  unfold SpreadNeighborSeries.Family.Regular.count SpreadNeighborTraceFamily.Family.width
  refine le_congr ?_ (.eqRefl _) (mul_le_mul_left (two*inst1 Z.places x) rank)
  ipra_ring

open SpreadNeighborShellSampling (density)

private theorem recast {p q f g C V D i u v : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ q) (hf : Γ ⊢[PRAAx] f ≐ g)
    (a : Γ ⊢[PRAAx] SpreadMassFormula.lower C (V*pw p (two*i*f)) D f i one two u v) :
    Γ ⊢[PRAAx] SpreadMassFormula.lower C (V*pw q (two*i*g)) D g i one two u v := by
  ipra_rw [hp,hf] at a using [SpreadMassFormula.subst_lower]
  exact a

theorem transport {A : Program} {Q : PTm 2} {p q f g x D i a : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ q) (hf : Γ ⊢[PRAAx] f ≐ g)
    (h : Γ ⊢[PRAAx] density A Q p i f x D a) :
    Γ ⊢[PRAAx] density A Q q i g x D a :=
  recast hp hf h

#print axioms fits_at
#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
