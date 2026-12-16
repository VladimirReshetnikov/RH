import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealSplit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealDimension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralFrame

/-! # Computing the real columns of a trace pair

An imaginary unit interchanges the two eigenspaces of star.
The matrix of the selected fixed columns and their imaginary
multiples has an explicit two-sided inverse up to a factor of two.
The dimension equality follows from those two equations. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalCoupled
open RationalStarAlgebraTraceForm (isStarAlg isStarAlg_invol_C)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i : PTm n}

theorem select_real (s : TracePair n) (star : Γ ⊢[PRAAx] isStarAlg s.E s.a s.C h)
    (unit : Γ ⊢[PRAAx] imaginary s.E s.a s.C h i) :
    Γ ⊢[PRAAx] s.realColumns h (realDimension s.C h) (realPart s.C h) i := by
  have action := imaginary_action star unit
  have basis := fixed_columns (isStarAlg_invol_C star)
  have fixed := basis.andE₁
  have anti := anti_columns action.andE₂ fixed
  have left := real_read action.andE₁ fixed anti basis.andE₂.andE₂
  have right := real_span action.andE₁ action.andE₂ basis.andE₂.andE₁
  have rank := double_inverse left right
  exact .andI rank.andE₁ (.andI fixed (.andI anti rank.andE₂))

#print axioms select_real

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
