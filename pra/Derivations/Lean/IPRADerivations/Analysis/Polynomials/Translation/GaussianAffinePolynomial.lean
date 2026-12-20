import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation

/-! An affine substitution in a Gaussian rational polynomial preserves the number
of coefficients and evaluates by composition. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.GaussianAffinePolynomial

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalTranslation (translated translated_length translation_evaluation subst_translated)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation subst_dilated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The table `P` (degree `N`) recentred at `c` and dilated by `m`: `z ↦ P(c + m·z)`. -/
def chartTable (P N c m : PTm n) : PTm n := dilated (translated P N c) N m
ipra_subst chartTable [subst_dilated,subst_translated]

theorem chart_length (P N c m : PTm n) : Γ ⊢[PRAAx] length (chartTable P N c m) ≐ succ N :=
  dilated_length _ _ _

/-- `chartTable P N c m (z) = P(c + m·z)`. -/
theorem chart_evaluation (P N c m z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (chartTable P N c m) z ≐ evaluate P (qadd c (qmul m z)) :=
  (dilation_evaluation (translated P N c) N m z (translated_length P N c)).eqTrans
    (translation_evaluation P N c (qmul m z) hP)

#print axioms chart_length
#print axioms chart_evaluation

end LeanProofs.IPRA.Analysis.GaussianAffinePolynomial
