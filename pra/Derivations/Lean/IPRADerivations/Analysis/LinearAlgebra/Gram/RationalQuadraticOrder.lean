import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables

/-! # Bounded trace orders of negative quadratic discriminant -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open RationalDeterminantOrder (dualWitness dual_congr diagLe_congr)
open RationalMatrixAlgebra
open RationalMetricGraph (TraceOrder power_top)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d x y z t : PTm n}

def tables (c d x y z t : PTm n) : TraceOrder n :=
  ⟨basis c, stdCol two zero, conjugation, two, frame x y z t, two+two+two, d⟩

theorem dual (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (repr : Γ ⊢[PRAAx] x*x+y*y+(z*z+t*t)+one ≐ two*c)
    (hc : Γ ⊢[PRAAx] le (two*c) d) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] dualWitness (metric c) (frame x y z t) two (two+two+two) d := by
  have pairing := frame_gram repr
  exact .andI (le_trans Common.one_le_two hd)
    (.andI (matEq_trans (matMul_congr_right _ _ _ _ pairing) (times_adjugate disc))
      (diagLe_congr (matEq_symm pairing) (matEq_refl _ _ _) (capped hc hd)))

theorem order (disc : Γ ⊢[PRAAx] d+one ≐ two*two*c)
    (repr : Γ ⊢[PRAAx] x*x+y*y+(z*z+t*t)+one ≐ two*c)
    (hc : Γ ⊢[PRAAx] le (two*c) d) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] (tables c d x y z t).valid := by
  have cert := dual_congr (matEq_symm (trace_metric c)) (dual disc repr hc hd)
  exact .andI Common.one_le_two (.andI (star c) (.andI (integer_basis c) (.andI integer_conjugation
    (.andI (power_top (power_basis c) Common.one_le_two) cert))))

#print axioms dual
#print axioms order

end LeanProofs.IPRA.Analysis.RationalQuadratic
