import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixSampleProduct
import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingRestrictedNode

/-! # Sampling a rectangular filling matrix

Use only the source column labels at every node of the quadrature.
The node weights and common normalization stay unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingNode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingExtension (aligned fits embedded embedding)
open GaussianGridMatrix (Grid)
open GaussianMatrixEnergy (scaledBody)
open GaussianRationalRightMapRank (rightMap)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D M W t : PTm n}

def rectangularSample (q : Grid n) (g σ G : PTm 2) (J D F d M y v B L p z Y s : PTm n) :=
  let m := retainedFillingCount D d
  let args := restrictedParameters D F d M y v B q.denominator L p q.mesh q.span Y s
  q.sample (scaledBody (restrictedBody g σ) G) J (pairT (pairT z args) (pairT m s)) m s

theorem sample_embedding (q : Grid n) (g σ G : PTm 2) (J F y v B L p z : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A (M*W)) (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (fit : Γ ⊢[PRAAx] fits D (M*W)) (align : Γ ⊢[PRAAx] aligned A D M W t) :
    let d := M*W
    let m := retainedFillingCount D d
    let s := retainedFillingCount A d
    let args := parameters D F d M y v B q.denominator L p q.mesh q.span
    let O := q.sample (scaledBody (matrixBody g σ) G) J (pairT (pairT z args) (pairT m m)) m m
    Γ ⊢[PRAAx] rightMap O (embedding A D M W t) m m s ≐
      rectangularSample q g σ G J D F d M y v B L p z (embedded A D M W t) s :=
  q.weighted_rightMap J G z
    (each_embedding g σ F y v B q.denominator L p q.mesh q.span (q.size J) ha hd fit align)

#print axioms sample_embedding

end LeanProofs.IPRA.Analysis.GaussianFillingNode
