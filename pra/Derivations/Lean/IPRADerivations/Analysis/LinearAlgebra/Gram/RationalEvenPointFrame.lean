import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointShortFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralFrame
import IPRADerivations.Core.Conjunction

/-! # A short point frame in even dimension

The covering algorithm uses the exact scale of the integral dual frame.
An upper bound for that scale suffices to state the energy estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalArgmin (rationalLE transitive)
open RationalCovering (even_frame_bound)
open RationalDeterminantOrder (dualWitness subst_dualWitness)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalProjectedEnergy (blockNorm blockGram)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMetricGraph.TraceOrder

theorem integral_dual_at (A : TraceOrder n) {h : PTm n} (v : Γ ⊢[PRAAx] A.valid)
    (i : Γ ⊢[PRAAx] A.integralFrame) (dim : Γ ⊢[PRAAx] A.dim ≐ h) :
    Γ ⊢[PRAAx] dualWitness (basisTraceGram A.E A.C h) A.frame h A.rows A.scale ⋏
      integerRect A.frame A.rows h := by
  ipra_rw [← dim] using [subst_dualWitness,subst_basisTraceGram,subst_integerRect]
  unfold valid boundedOrder at v
  ipra_rcases v as ⟨_,_,_,_,_,w⟩
  exact .andI w i

#print axioms integral_dual_at

end RationalMetricGraph.TraceOrder

namespace RationalDoubleCoset

variable {L : PTm 2} {E a C U D t X r K N : PTm n}

theorem short_point_even (f : PTm n) (hu : Γ ⊢[PRAAx] le one U)
    (big : Γ ⊢[PRAAx] le (num 5) K) (cap : Γ ⊢[PRAAx] le K N)
    (b : Γ ⊢[PRAAx] traceBasis E a C (two*f))
    (point : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C (two*f)) U (two*f) D t)
    (w : Γ ⊢[PRAAx] dualWitness (basisTraceGram E C (two*f)) X (two*f) r K)
    (ix : Γ ⊢[PRAAx] integerRect X r (two*f)) :
    let h := two*f
    let m := U*h
    let H := basisTraceGram E C h
    let Y := shortPointFrame L E C U h D t K
    let B := num 6*N*(f*U*(f*U))
    Γ ⊢[PRAAx] regularGL E a U h Y ⋏
      rationalLE (blockNorm H Y U h) (natCode (U*(two*(B*B)))) ⋏
      integerRect (blockGram H Y U h) m m := by
  intro h m H Y B
  have large : Γ ⊢[PRAAx] le (num 5) (U*K) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hu big)
  have y := short_point_bound hu large b point w ix
  have z := mul_le_mul_left (m*m) cap
  have bound := le_trans (mul_le_mul_left (num 4*U) (Common.mul_le_mul z z))
    (even_frame_bound U f N)
  exact ipra_and [y.andE₁, transitive y.andE₂ (natCode_order _ _ bound),
    pointFrame_integer_gram b point w ix y.andE₁]

#print axioms short_point_even

end RationalDoubleCoset
end LeanProofs.IPRA.Analysis
