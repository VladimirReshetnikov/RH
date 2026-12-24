import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightTriangle

/-! # Homogeneous bounds on integral columns

The approximation argument uses three laws of the size function.
Record them for arbitrary column terms in the same proof context.
The last lemma applies all three to a scaled difference. -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open RationalIntegralBlocks (integerRect integer_add integer_neg)
open RationalImageTransport (integer_scale)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n} {s : PTm n → PTm n}

structure Gauge (Γ : List (Fm PTm n)) (d : PTm n) (s : PTm n → PTm n) : Prop where
  congr : ∀ {X Y}, (Γ ⊢[PRAAx] integerRect X d one) → (Γ ⊢[PRAAx] integerRect Y d one) →
    (Γ ⊢[PRAAx] matEq X Y d one) → (Γ ⊢[PRAAx] s X ≐ s Y)
  scale : ∀ (q) {X}, (Γ ⊢[PRAAx] integerRect X d one) →
    (Γ ⊢[PRAAx] s (scaleMat (natCode q) X d one) ≐ q * s X)
  sub : ∀ {X Y}, (Γ ⊢[PRAAx] integerRect X d one) → (Γ ⊢[PRAAx] integerRect Y d one) →
    (Γ ⊢[PRAAx] le (s (matSub X Y d one)) (s X + s Y))

theorem height_gauge (Γ : List (Fm PTm n)) (d : PTm n) :
    Gauge Γ d (fun X => height X d) :=
  ⟨height_congr,fun q => height_scale q,height_sub⟩

theorem Gauge.difference (hs : Gauge Γ d s) {U X Y R t : PTm n}
    (iu : Γ ⊢[PRAAx] integerRect U d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode R) U d one)
      (matSub X (scaleMat (natCode t) Y d one) d one) d one) :
    Γ ⊢[PRAAx] le (R * s U) (s X + t * s Y) := by
  have it := integer_scale t iy
  have e := hs.congr (integer_scale R iu) (integer_add ix (integer_neg it)) eq
  exact le_congr (e.eqSymm.eqTrans (hs.scale R iu))
    (congrAdd (.eqRefl _) (hs.scale t iy)) (hs.sub ix it)

#print axioms height_gauge
#print axioms Gauge.difference

end LeanProofs.IPRA.Analysis.RationalColumnHeight
