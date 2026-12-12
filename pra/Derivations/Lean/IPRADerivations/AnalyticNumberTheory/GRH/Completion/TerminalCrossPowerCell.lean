import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalVariableHornerBudget
import IPRADerivations.Analysis.Polynomials.Products.Powers.GaussianRationalPolynomialPowers

/-! A sharper coefficient test for algebraic evaluations. Reduce a
positive power of the cell polynomial modulo the field polynomial.
At an approximate root the quotient contributes only in proportion to
the measured residual. The common power is then removed exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPowerCell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder reduction_evaluation
  subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalPolynomialPowers (power power_length power_evaluation subst_power)
open GaussianRationalReciprocal (bounded_product bounded_sum bound_congr)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalVariableHornerBudget
  (size denominator size_prefix denominator_positive subst_size subst_denominator)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length subst_coefficients)
open TerminalCrossPolynomial (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def price (Q T R N L A B s : PTm n) :=
  let U := size Q R (length Q)
  let V := denominator Q
  let W := size T R (length T)
  let Z := denominator T
  le ((N*U*Z+W*(L*V))*pw B s) (pw A s*((L*V)*Z))

def small (P d F m R N L A B s : PTm n) :=
  let H := power (coefficients P (succ d)) d s
  price (reducedQuotient F H m (s*d)) (reducedRemainder F H m (s*d)) R N L A B s

ipra_subst price [subst_size,subst_length,subst_denominator]
ipra_subst small [subst_price,subst_reducedQuotient,subst_reducedRemainder,subst_power,subst_coefficients]

theorem bound (P d F m R N L A B s z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry F zero ≐ qone)
    (hs : Γ ⊢[PRAAx] le one s) (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] bounded z R one) (root : Γ ⊢[PRAAx] bounded (evaluate F z) N L)
    (h : Γ ⊢[PRAAx] small P d F m R N L A B s) :
    Γ ⊢[PRAAx] bounded (value P d z) A B := by
  let C := coefficients P (succ d)
  let H := power C d s
  let Q := reducedQuotient F H m (s*d)
  let T := reducedRemainder F H m (s*d)
  have pos := positive_product _ _ hL (denominator_positive Q)
  have first := bounded_product _ _ _ _ _ _ hL (denominator_positive Q) root
    (size_prefix Q R z (length Q) hz (le_refl _))
  have both := bounded_sum _ _ _ _ _ _ pos (denominator_positive T) first
    (size_prefix T R z (length T) hz (le_refl _))
  have eq := (power_evaluation C d s z (coefficients_length _ _)).eqSymm.eqTrans
    (reduction_evaluation F H m (s*d) z hm len monic (power_length _ _ _))
  apply TerminalCrossPower.reflect _ _ _ s hs hB
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ pos (denominator_positive T))
    (pw_one_le hB s) h (bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) both)

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossPowerCell
