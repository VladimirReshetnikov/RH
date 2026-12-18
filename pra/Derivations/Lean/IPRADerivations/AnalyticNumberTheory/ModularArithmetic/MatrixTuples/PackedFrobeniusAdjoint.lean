import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrobeniusTrace
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAssociativity

/-! # Adjoints of left and right multiplication on residue rectangles -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

theorem frobenius_left (m l d A X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frobenius p m d (mul p m l d A X) Y ≐
      frobenius p l d X (mul p l m d (transpose p m l A) Y) := by
  refine (frobenius_trace _ _ _ _ hp).eqTrans (Prf.eqTrans ?_ (frobenius_trace _ _ _ _ hp).eqSymm)
  exact trace_eq _ _ ((mul_eq _ _ _ _ (transpose_mul _ _ _ _ _ hp) (.eqRefl _)).eqTrans
    (mul_assoc _ _ _ _ _ _ _ hp))

theorem frobenius_right (m l d X B Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frobenius p m d (mul p m l d X B) Y ≐
      frobenius p m l X (mul p m d l Y (transpose p l d B)) := by
  refine (frobenius_trace_swap _ _ _ _ hp).eqTrans
    (Prf.eqTrans ?_ (frobenius_trace_swap _ _ _ _ hp).eqSymm)
  exact trace_eq _ _ ((mul_eq _ _ _ _ (.eqRefl _) (transpose_mul _ _ _ _ _ hp)).eqTrans
    (mul_assoc _ _ _ _ _ _ _ hp).eqSymm)

#print axioms frobenius_left
#print axioms frobenius_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
