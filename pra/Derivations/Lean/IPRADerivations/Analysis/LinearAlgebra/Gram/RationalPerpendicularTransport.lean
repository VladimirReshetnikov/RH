import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPerpendicularColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrefixTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Perpendicular prefixes before and after a change of form

Suppose DX is an isometry and D fixes the reference frame F.
Pulling the metric back along D makes the initial columns of both
F and XF perpendicular to their respective full frames. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCayley

open_ipra
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry_rect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H U F B X D d r w : PTm n}

theorem perpendicular_transport (small : Γ ⊢[PRAAx] le r w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U d d) H d d)
    (cols : Γ ⊢[PRAAx] matEq (matMul U F d d w) B d w) :
    (Γ ⊢[PRAAx] perpendicular H F F d r w) ↔ (Γ ⊢[PRAAx] perpendicular G B B d r w) := by
  have first := matMul_congr_left G r d d (transpose_congr_matEq (product_prefix small cols))
  have same := matEq_trans (pairing_isometry_rect G H U F F d d r w iso)
    (matEq_trans (matMul_congr_left _ _ _ _ first) (matMul_congr_right _ _ _ _ cols))
  exact ⟨fun h => matEq_trans (matEq_symm same) h, fun h => matEq_trans same h⟩

theorem perpendicular_pair (small : Γ ⊢[PRAAx] le r w)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G (matMul D X d d d) d d) G d d)
    (fix : Γ ⊢[PRAAx] matEq (matMul D F d d w) F d w)
    (form : Γ ⊢[PRAAx] matEq (metricGram G D d d) H d d)
    (perp : Γ ⊢[PRAAx] perpendicular G F F d r w) :
    let A := matMul X F d d w
    Γ ⊢[PRAAx] perpendicular H A A d r w ⋏ perpendicular H F F d r w := by
  intro A
  have step := matEq_trans (metricGram_right_factor G D X d d d)
    (metricGram_congr_matEq form (matEq_refl X d d))
  have move := matEq_trans (matEq_symm step) iso
  exact .andI ((perpendicular_transport small move (matEq_refl A d w)).mp perp)
    ((perpendicular_transport small form fix).mpr perp)

#print axioms perpendicular_transport
#print axioms perpendicular_pair

end LeanProofs.IPRA.Analysis.RationalCayley
