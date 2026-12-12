import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelScale

/-! Inputs for one of the two level primes at accuracy 8 b².
The character program is the trace of the normalized matrices.
No separate principal matrix or principal trace is supplied. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadClassPairing (central coeff character meanEnergy model approximate)
open SpreadGramError (removed centered approximation)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)

structure Level (n : ℕ) where
  matrices : PTm 2
  perm : PTm 2
  inv : PTm 2
  size : PTm n
  group : PTm n
  projection : PTm n
  input : PTm n

namespace Level

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Level n)

def principal (b d : PTm n) :=
  model s.matrices s.size d (coefficient b) s.projection s.input (num 16*d)

def tests (b d : PTm n) :=
  let k := coefficient b
  let x := pairT k s.projection
  let y := pairT d s.input
  le one s.size ⋏ le one s.group ⋏ orthogonal s.projection s.size ⋏
    central coeff s.perm s.inv s.size s.group x y ⋏
    positive (qsub (naturalPoint two) (qmul (naturalPoint (k*k)) (cell s.projection zero zero))) ⋏
    positive (qsub (naturalPoint two) (meanEnergy (character s.matrices) s.perm s.size s.group x y))

def residual (b d M X : PTm n) :=
  let D := centered (gram X M d) (s.principal b d) d (num 32+num 32)
  positive (qsub (naturalPoint d) (energy D d d))

theorem paid (b d M X : PTm n)
    (a : Γ ⊢[PRAAx] s.tests b d) (e : Γ ⊢[PRAAx] s.residual b d M X) :
    Γ ⊢[PRAAx] approximation X (s.principal b d) M d (num 64) (num 32) := by
  dsimp only [tests] at a
  ipra_rcases a as ⟨hn,hg,hp,hc,hx,hy⟩
  exact approximate s.matrices s.perm s.inv s.size s.group (coefficient b) s.projection s.input
    two two (num 16*d) d (num 64) (num 32) X M
    (.andI hn (.andI hg (.andI hp (.andI hc (.andI hx (.andI hy (dimension_price _)))))))
    (by ipra_le!) e

#print axioms paid

end Level
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale
