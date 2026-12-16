import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRelation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastMotion

/-! # Transporting an ambient frame

A change of coordinates preserves the three frame equations when
the column family is pulled back by the inverse transition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (inverse_image isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F Y Z p h r d : PTm n}

theorem frame_compose (x : Coordinates n)
    (base : Γ ⊢[PRAAx] x.frame Y p h r d)
    (map : Γ ⊢[PRAAx] matEq (matMul F Z d d (r+h)) Y d (r+h)) :
    Γ ⊢[PRAAx] (x.compose F p h d r).frame Z p h r d := by
  have read (A m : PTm n) := matEq_trans (matMul_assoc A F Z m d d (r+h))
    (matMul_congr_right A m d (r+h) map)
  unfold frame at base
  ipra_rcases base as ⟨pos,con,last⟩
  exact .andI (matEq_trans (read x.pos p) pos) (.andI (matEq_trans (read x.constraint r) con)
    (matEq_trans (read x.negPart h) last))

theorem frame_pull (x : Coordinates n)
    (base : Γ ⊢[PRAAx] x.frame Y p h r d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    Γ ⊢[PRAAx] (x.compose F p h d r).frame (matMul (ratInv F d) Y d d (r+h)) p h r d :=
  x.frame_compose base (inverse_image Y _ (isometry_nonzero nz iso))

#print axioms frame_compose
#print axioms frame_pull

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
