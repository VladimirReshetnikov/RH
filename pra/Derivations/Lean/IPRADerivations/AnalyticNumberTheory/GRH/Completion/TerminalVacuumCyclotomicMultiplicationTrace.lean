import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicMatrixResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicEmbeddingTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTraceTransfer
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianRationalSlackRemoval

/-! The trace of the stored rational multiplication matrix is the
exact coefficient fold of signed cyclotomic Ramanujan traces. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicMultiplicationTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical)
open GaussianRationalSlackRemoval (precision slack slack_removal_at)
open GaussianTranslatedNonconstant (recode_eq)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients degree)
open TerminalVacuumCyclotomicHornerTrace (exactTrace)
open TerminalVacuumCyclotomicMatrixResidual (diagonal multiplication residualCap)
open TerminalVacuumCyclotomicPrimitiveInverse (matrix inverse entryCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def arithmeticTrace (G P : PTm n) := exactTrace (coefficients G P) (degree P) P
def matrixTrace (G P : PTm n) := trace (multiplication G P) (phi P)

def charge (G P : PTm n) := phi P*(phi P*(entryCap P*residualCap G P))+one
def observation (G P t : PTm n) :=
  (TerminalVacuumCyclotomicPairSeparation.clock P+TerminalVacuumCyclotomicResidualClock.clock P t)+
    TerminalVacuumCyclotomicEmbeddingTrace.clock G P t

/-- The sampled diagonal estimate transfers to the literal stored
multiplication matrix with a numerator independent of phase accuracy. -/
theorem observed (k G p t : PTm n) (shape : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero)
    (late : Γ ⊢[PRAAx] le (observation G (succ k) t) p) :
    Γ ⊢[PRAAx] distanceBounded (matrixTrace G (succ k)) (arithmeticTrace G (succ k))
      (charge G (succ k)) (unit t) := by
  let P := succ k
  let m := phi P
  let sep := TerminalVacuumCyclotomicPairSeparation.clock P
  let res := TerminalVacuumCyclotomicResidualClock.clock P t
  let a := TerminalVacuumCyclotomicEmbeddingTrace.clock G P t
  have hP := Common.one_le_succ (Γ := Γ) k
  have packed : Γ ⊢[PRAAx] le (sep+res) p := le_trans (le_add_right _ _) late
  have sepLate : Γ ⊢[PRAAx] le sep p := le_trans (le_add_right _ _) packed
  have resLate : Γ ⊢[PRAAx] le res p := le_trans (le_add_left _ _) packed
  have diagLate : Γ ⊢[PRAAx] le a p := le_trans (le_add_left _ _) late
  have inv := TerminalVacuumCyclotomicPrimitiveInverse.certified p P hP sepLate
  have err := TerminalVacuumCyclotomicMatrixResidual.entries k G p t shape resLate
  have cross := GaussianRationalTraceTransfer.transfer (diagonal G p P) (matrix p P) (multiplication G P)
    (inverse p P) m (entryCap P) (residualCap G P) (unit t) (unit_positive t)
      inv.andE₁ inv.andE₂.andE₁ inv.andE₂.andE₂ err
  have compare : Γ ⊢[PRAAx] distanceBounded (trace (diagonal G p P) m) (arithmeticTrace G P) one (unit t) :=
    TerminalVacuumCyclotomicEmbeddingTrace.observed_trace G p P t hP diagLate
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t)
    (distance_symmetric _ _ _ _ (unit_positive t) cross) compare

/-- Exact trace of multiplication by a rational cyclotomic power-basis
element. The closed Gaussian slack-removal precision is computed from
the fixed arithmetic trace and matrix trace, so no limit is assumed. -/
theorem exact_trace (k G : PTm n) (shape : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero) :
    Γ ⊢[PRAAx] matrixTrace G (succ k) ≐ arithmeticTrace G (succ k) := by
  let P := succ k
  let U := matrixTrace G P
  let V := arithmeticTrace G P
  let D := qsub U V
  let C := charge G P
  let t := precision D zero one C
  let p := observation G P t
  have near : Γ ⊢[PRAAx] distanceBounded U V C (unit t) := observed k G p t shape (le_refl _)
  have guard : Γ ⊢[PRAAx] slack D zero one C t :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring)
      (show Γ ⊢[PRAAx] pw two t ≐ one*pw two t from (one_mul _).eqSymm) near
  have vanish := slack_removal_at D zero one C (le_refl _) guard
  have norm := GaussianRationalMetric.bounded_zero_norm D (GaussianRationalL1.rawGaussian D)
    (GaussianRationalL1.rawDen D) one (GaussianRationalL1.raw_den_positive D) (le_refl _)
    (GaussianRationalL1.raw_represents D) vanish
  have diff := GaussianRationalFiniteRoots.canonical_zero_of_norm_zero D (qsub_canonical U V) norm
  have same := (GaussianRationalValueEquality.recode_eq_iff_difference_zero U V).iffMpr diff
  have uCanonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := sum_canonical _ _ _
  have vCanonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical V := sum_canonical _ _ _
  exact (recode_eq U uCanonical).eqSymm.eqTrans (same.eqTrans (recode_eq V vCanonical))

#print axioms observed
#print axioms exact_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicMultiplicationTrace
