import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionShiftEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceSeed

/-! Build the polynomial from the Mellin window. Both its degree
and the precision on the seed disk can be computed before the
table is constructed, using a bound on the unweighted polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 2700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMellinTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ChartDictionaryAffine (centreCap)
open RHContourSeed (seed)
open RHContourShiftedSeed (rightCentre)
open WeightedContourNode (windowTable)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal qone)
open OrdinaryInvolutionShiftEndpoint (analytic)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourLaplaceSeed (seed_of_samples)
open RHContourMellinWindow (weightBody data polynomial polynomial_length)
open RHContourShiftContinuation (degree seedPrecision regular)
open RHContourWindow (Window)
open RHContourWindowWeight (cost contour_caps right_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (g : Grid) (w : Window n) (N x p B : PTm n)

def limit := B*cost w.J w.H w.f w.r0
def order := degree w (limit w B)
def digits := seedPrecision w (limit w B)
def table := polynomial g (order w B) N x p w.C w.E w.K w.κ w.f w.r0

def covers := RHContourEnvelope.covers w.J w.C w.E w.H (table g w N x p B) B
def samples := RHContourLaplaceSeed.samples (weightBody g) (RHContourMellinWindow.logBody g) w.J w.H w.S N
  (order w B) (data x p w.C w.E w.K w.κ w.f) (qsub w.r0 qone)
  w.K w.C w.E w.κ w.f w.Ru w.Rt (digits w B)

theorem table_length :
    Γ ⊢[PRAAx] length (table g w N x p B) ≐ succ (order w B) :=
  polynomial_length _ _ _ _ _ _ _ _ _ _ _

theorem estimates_of_seed
    (hE : Γ ⊢[PRAAx] le one w.E) (hES : Γ ⊢[PRAAx] le w.E w.S)
    (hC : Γ ⊢[PRAAx] le w.C w.E) (left : Γ ⊢[PRAAx] le (w.S*(w.C+one)) (w.X*w.E))
    (hX : Γ ⊢[PRAAx] le w.X (two*w.S)) (hU : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (poly : Γ ⊢[PRAAx] regular w (limit w B))
    (cap : Γ ⊢[PRAAx] covers g w N x p B)
    (make : (Γ ⊢[PRAAx] centreCap (table g w N x p B) (rightCentre w.J w.S) one (two*w.S) B one) →
      (Γ ⊢[PRAAx] seed (windowTable (table g w N x p B) (order w B) w.f w.r0)
        w.K w.rb w.κ w.f w.r0 w.Ru w.Rt (rightCentre w.J w.S) w.S (digits w B))) :
    Γ ⊢[PRAAx] analytic {w with Pw := table g w N x p B} (limit w B) := by
  let Pw := table g w N x p B
  let d := order w B
  have hS := le_trans hE hES
  have hP := table_length (Γ := Γ) g w N x p B
  have contour := RHContourEnvelope.contour w.J w.C w.E w.H Pw B w.S w.X w.U hE hES left hX hU cap
  have right := RHContourEnvelope.right w.J w.C w.E w.H Pw B w.S hE hES
    (by ipra_le! with [hE,hC]) cap
  refine .andI poly ?_
  exact .andI (contour_caps w.J w.S w.X w.U w.H Pw d w.f w.r0 B hS hX hU hP contour)
    (.andI (right_cap w.J w.H w.S Pw d w.f w.r0 B hS hP right)
      (make right))

theorem estimates
    (hE : Γ ⊢[PRAAx] le one w.E) (hES : Γ ⊢[PRAAx] le w.E w.S)
    (hC : Γ ⊢[PRAAx] le w.C w.E) (left : Γ ⊢[PRAAx] le (w.S*(w.C+one)) (w.X*w.E))
    (hX : Γ ⊢[PRAAx] le w.X (two*w.S)) (hU : Γ ⊢[PRAAx] le w.U (w.S*w.H))
    (hf : Γ ⊢[PRAAx] qmul w.f (reciprocal w.f) ≐ qone)
    (poly : Γ ⊢[PRAAx] regular w (limit w B))
    (cap : Γ ⊢[PRAAx] covers g w N x p B) (near : Γ ⊢[PRAAx] samples g w N x p B) :
    Γ ⊢[PRAAx] analytic {w with Pw := table g w N x p B} (limit w B) := by
  have hS := le_trans hE hES
  exact estimates_of_seed g w N x p B hE hES hC left hX hU poly cap fun _ =>
    seed_of_samples (weightBody g) (RHContourMellinWindow.logBody g) w.J w.H w.S N (order w B)
      (data x p w.C w.E w.K w.κ w.f) (qsub w.r0 qone) w.K w.C w.E w.κ w.f w.Ru w.Rt
      (digits w B) hS hE hC hf near

#print axioms table_length
#print axioms estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionMellinTable
