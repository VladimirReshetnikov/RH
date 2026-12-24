import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationCollision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationIdentity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # Simultaneous approximation of a signed integral column

For positive J and Q find a positive multiplier at most Q^d and
an integral shift by JQ so that all coordinates have magnitude
at most J. The multiplier, shift and error are arithmetic terms. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open RationalBlockTriangular (matAdd)
open RationalDigitColumns (difference subst_difference difference_integer difference_bound)
open RationalEmbeddedLength (entries)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectQuotient subst_rectQuotient rectKey_quotient)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalResidueColumn (code subst_code)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V d J Q : PTm n}

def multiplier (V d J Q : PTm n) := monus (second V d J Q) (first V d J Q)

def shiftColumn (V d J Q : PTm n) :=
  rectQuotient Q (adjust V d J (second V d J Q)) (adjust V d J (first V d J Q)) d one

def residual (V d J Q : PTm n) :=
  difference d (succ J)
    (code (scaleMat (natCode (second V d J Q)) V d one) d J (succ J))
    (code (scaleMat (natCode (first V d J Q)) V d one) d J (succ J))

ipra_subst multiplier [subst_first,subst_second]
ipra_subst shiftColumn [subst_rectQuotient,subst_adjust,subst_first,subst_second]
ipra_subst residual [subst_difference,subst_code,subst_scaleMat,subst_natCode,subst_first,subst_second]

theorem approximate (iv : Γ ⊢[PRAAx] integerRect V d one)
    (hj : Γ ⊢[PRAAx] le one J) (hq : Γ ⊢[PRAAx] le one Q) :
    let l := multiplier V d J Q
    let Z := shiftColumn V d J Q
    let W := residual V d J Q
    Γ ⊢[PRAAx] le one l ⋏ le l (pw Q d) ⋏ integerRect Z d one ⋏ integerRect W d one ⋏
      entries W d one J ⋏ matEq W
        (matAdd (scaleMat (natCode l) V d one) (scaleMat (natCode (J*Q)) Z d one) d one) d one := by
  intro l Z W
  let i := first V d J Q
  let j := second V d J Q
  ipra_rcases collision V d J hq as ⟨hi,top,same⟩
  have r := RationalResidueColumn.round (integer_scale i iv) hj (le_succ_self J)
  have s := RationalResidueColumn.round (integer_scale j iv) hj (le_succ_self J)
  have e := rectKey_quotient hq s.andE₂.andE₁ r.andE₂.andE₁ same
  refine .andI (Common.one_le_monus_of_lt i j hi)
    (.andI (le_trans (Common.monus_le_self j i) top) (.andI e.andE₁ ?_))
  exact .andI (difference_integer _ _ _ _) (.andI (difference_bound _ _ _ _)
    (combine hi r.andE₂.andE₂ s.andE₂.andE₂ e.andE₂))

#print axioms approximate

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
