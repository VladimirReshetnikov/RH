import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointCodes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointRelation

/-! # Class comparison after tabulating the two inputs

The original points can use any decoder and any common finite
support bound. The comparison of their codes tests the original
level relation, including its existential rational isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L : PTm 2} {E a C U h D t u w : PTm n}

theorem coded_test (z : PTm n)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t) :
    Γ ⊢[PRAAx] rowTest codeRows codeIndex E a C U h (pointCode L D t) z ≐ zero := by
  dsimp only [rowTest]
  rw [codeIndex_at]
  exact (isometricPointTest_iff codeRows E a _ U h _ _).iffMpr
    ((pointCode_isometric_iff L E a _ U h D t).iffMp f)

theorem coded_comparison (F : TransportLevel) (K c z : PTm n)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (f : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (g : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u) :
    Γ ⊢[PRAAx] Fm.iff (pairTest F codeRows codeIndex E a C U h K c w
        (pointCode L D t) (pointCode L D u) z ≐ zero)
      (equivalentAt F L E a (basisTraceGram E C h) U h D c t u) := by
  have e := pair_same (Γ := Γ) codeRows codeIndex E C U h K (pointCode L D t) (pointCode L D u) z
  rw [codeIndex_at,codeIndex_at] at e
  refine (pairTest_iff F K c b tr (coded_test z f) (coded_test z g)).iffTrans ?_
  exact same_point_equivalent F E a _ c
    (same_point_trans e.andE₁ (same_point_symm (pointCode_same L (U*h) D t)))
    (same_point_trans e.andE₂ (same_point_symm (pointCode_same L (U*h) D u)))

#print axioms coded_test
#print axioms coded_comparison

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
