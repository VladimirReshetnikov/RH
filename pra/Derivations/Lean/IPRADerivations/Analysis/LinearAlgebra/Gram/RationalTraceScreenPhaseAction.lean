import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagWeightedAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenSign
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOmittedRows

/-! # Cancel reweighted phase samples at an obstructed motion

Only the adapted motion acts on the samples. Its linear isometry
suffices, with no integrality or congruence test. A row with zero
amplitude requires no action. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCoupled (traceSimilarity)
open RationalIntegralPlane (inclusions)
open RationalMatrixAlgebra
open RationalMatrixFamilies
open RationalNegacyclic (weightedRow products data)
open RationalTailSystem (weightedAction selected_of_weighted)
open TraceDiagram (orderAt)

structure PhaseFamily where
  original : PTm 2
  adapted : PTm 2
  motion : PTm 2
  metric : PTm 2
  left : PTm 2
  right : PTm 2
  transport : PTm 2
  phase : PTm 2
  forward : PTm 2
  inverse : PTm 2

namespace PhaseFamily

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S : PhaseFamily} {X A g t f N E a C k J b d m z P D q l r : PTm n}

def samples (S : PhaseFamily) := products S.metric S.left S.right

def amplitude (S : PhaseFamily) (k J b d m z : PTm n) :=
  weightedRow S.adapted S.metric S.left S.right J k b d m z z

def responds (S : PhaseFamily) (X A g t f N E a C k J b d m z : PTm n) :=
  let h := two*f
  let u := g+one+(t+t)
  let L := inclusions (g*h) h (t*h)
  let j := position X g t f
  neg (j ≐ t) ⟶ neg (matEq (S.amplitude k J b d m z) (zeroMat m m) m m) ⟶
    isometric X A g t f N E a C ⋏
    (lt j t ⟶ weightedAction S.adapted S.metric S.left S.right S.transport S.phase
      S.forward S.inverse J k b d m z z E a (signMetric A g t f N E C)
      (matMul X L (u*h) (u*h) (t*h+h)) L u j h)

theorem failed (ord : Γ ⊢[PRAAx] orderAt E a C f D q l r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (bad : Γ ⊢[PRAAx] neg (position X g t f ≐ t))
    (law : Γ ⊢[PRAAx] S.responds X A g t f N E a C k J b d m z) :
    Γ ⊢[PRAAx] matEq (S.amplitude k J b d m z) (zeroMat m m) m m := by
  apply matEq_of_double_neg
  ipra_enter [nz] with [ord,sim,hn,bad,law]
  have h := (law.impE bad).impE nz
  exact bad.impE (position_of_isometric_sign ord sim hn h.andE₁ nz (selected_of_weighted h.andE₂))

def omitted (S : PhaseFamily) := omitWeights (check S.motion) blocks S.adapted

theorem row_zero {i v y : PTm n} (ord : Γ ⊢[PRAAx] orderAt E a C f D q l r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N) :
    let w := pairT i (input v m g t f y)
    (Γ ⊢[PRAAx] S.responds (inst2 S.motion k w) A g t f N E a C k J b d m w) →
    (Γ ⊢[PRAAx] matEq (sumAt S.omitted S.samples k J m w (data b d m w)) (zeroMat m m) m m) := by
  intro w law
  ipra_rcases eq_or_ne (inst2 (check S.motion) k w) (inst2 blocks k w) as hit | miss
    with [ord,sim,hn,law]
  · exact omitted_row_hit S.adapted S.samples J m _ hit
  refine matEq_trans (omitted_row_miss S.adapted S.samples J m _ miss) ?_
  have eq := check_at (Γ := Γ) S.motion i k v m g t f y
  have ht := blocks_at (Γ := Γ) i k v m g t f y
  exact failed ord sim hn (.impI (miss.wk.impE (eq.wk.wk.eqTrans
    (Prf.hyp0.eqTrans ht.wk.wk.eqSymm)))) law

#print axioms failed
#print axioms row_zero

end PhaseFamily
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
