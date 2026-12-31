import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiHigh
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiLow

/-! # Computing a rational Jacobi rotation

Two comparisons suffice. Use the parametrized circle for p² ≤ h².
Otherwise the sign of hp picks the sign of 4/5. The comparisons
and both coordinates are primitive recursive terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open LeanProofs.IPRA.Signum (sg)
open RationalArgmin (rationalLE left subst_left comparison_zero comparison_one)
open RationalArithmetic (multiply select select_zero select_one subst_select)
open RationalDivision (positive)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (positive_square_of_nonzero)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y h p : PTm n}

def choose (x y a b : PTm n) := select (sg (monus (left x y) (left y x))) a b

def lowSin (h p : PTm n) := choose scalarZero (multiply h p) lowMinus lowPlus
def cosine (h p : PTm n) := choose (sq p) (sq h) (highCos h p) lowCos
def sine (h p : PTm n) := choose (sq p) (sq h) (highSin h p) (lowSin h p)

ipra_subst choose [subst_select,subst_left]
ipra_subst lowSin [subst_choose,subst_lowMinus,subst_lowPlus]
ipra_subst cosine [subst_choose,subst_sq,subst_highCos,subst_lowCos]
ipra_subst sine [subst_choose,subst_sq,subst_highSin,subst_lowSin]

theorem choose_first (a b : PTm n) (h : Γ ⊢[PRAAx] rationalLE x y) :
    Γ ⊢[PRAAx] choose x y a b ≐ a := select_zero _ _ _ (comparison_zero h)

theorem choose_second (a b : PTm n) (h : Γ ⊢[PRAAx] lt (left y x) (left x y)) :
    Γ ⊢[PRAAx] choose x y a b ≐ b := select_one _ _ _ (comparison_one h)

theorem low_step (hp : Γ ⊢[PRAAx] positive (sq p))
    (small : Γ ⊢[PRAAx] rationalLE (sq h) (sq p)) :
    Γ ⊢[PRAAx] rotation lowCos (lowSin h p) ⋏ shrinks h p lowCos (lowSin h p) := by
  unfold lowSin
  ipra_cases (lt_or_le (left (multiply h p) scalarZero) (left scalarZero (multiply h p)))
    as [neg,pos] with [hp,small]
  · ipra_rw [choose_second lowMinus lowPlus neg] using [subst_rotation,subst_shrinks]
    exact plus_step hp small (le_of_lt neg)
  · ipra_rw [choose_first lowMinus lowPlus pos] using [subst_rotation,subst_shrinks]
    exact minus_step hp small pos

theorem step (h : PTm n) (hp : Γ ⊢[PRAAx] positive (sq p)) :
    Γ ⊢[PRAAx] rotation (cosine h p) (sine h p) ⋏ shrinks h p (cosine h p) (sine h p) := by
  unfold cosine sine
  ipra_cases (lt_or_le (left (sq h) (sq p)) (left (sq p) (sq h))) as [small,large] with [hp]
  · ipra_rw [choose_second (highCos h p) lowCos small,choose_second (highSin h p) (lowSin h p) small]
      using [subst_rotation,subst_shrinks]
    exact low_step hp (le_of_lt small)
  · ipra_rw [choose_first (highCos h p) lowCos large,choose_first (highSin h p) (lowSin h p) large]
      using [subst_rotation,subst_shrinks]
    exact high_step hp large

theorem step_of_nonzero (h : PTm n) (hp : Γ ⊢[PRAAx] nonzero p) :
    Γ ⊢[PRAAx] rotation (cosine h p) (sine h p) ⋏ shrinks h p (cosine h p) (sine h p) :=
  step h (positive_square_of_nonzero hp)

#print axioms subst_choose
#print axioms subst_lowSin
#print axioms subst_cosine
#print axioms subst_sine
#print axioms choose_first
#print axioms choose_second
#print axioms low_step
#print axioms step
#print axioms step_of_nonzero

end LeanProofs.IPRA.Analysis.RationalJacobi
