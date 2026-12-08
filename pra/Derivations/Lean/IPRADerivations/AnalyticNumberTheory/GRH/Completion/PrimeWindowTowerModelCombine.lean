import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct

/-!
# Three operations on coefficient tables

For coefficient tables `S`, `T` (coefficients in descending order) and a Gaussian rational `c`:

* `joined S T` has length `length S + length T` and value `S(z) + T(z)` (`joined_evaluation`);
  the two tables may have different lengths.
* `shifted S c` has length `length S + 1` and value `(z - c)·S(z)` (`shifted_evaluation`).
* `plusOne T m`, for a table `T` of length `m+1`, has length `m+1` and value `1 + T(z)`
  (`plus_one_evaluation`).

`poleFactor S c = plusOne (shifted S c) (length S)` has the value `1 + (z - c)·S(z)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelCombine

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalCoefficientScaling (evaluation_linearity scaled scaled_length)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalMonicReduction (singleton singleton_evaluation singleton_length)
open GaussianRationalPolynomialBuffers (added added_evaluation added_length appendZero
  append_evaluation append_length distribute_right leftPad pad_evaluation pad_length)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qone qone_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The table of `S(X) + T(X)`. -/
def joined (S T : PTm n) : PTm n :=
  added (leftPad S (length T)) (leftPad T (length S)) (length S+length T)

theorem joined_length (S T : PTm n) : Γ ⊢[PRAAx] length (joined S T) ≐ length S+length T :=
  added_length _ _ _

theorem joined_evaluation (S T z : PTm n) :
    Γ ⊢[PRAAx] evaluate (joined S T) z ≐ qadd (evaluate S z) (evaluate T z) :=
  (added_evaluation _ _ _ z ((pad_length S (length T)).eqTrans (add_comm _ _))
    (pad_length T (length S))).eqTrans
    (qadd_congr (pad_evaluation S _ z) (pad_evaluation T _ z))

/-- The table of `(X - c)·S(X)`. -/
def shifted (S c : PTm n) : PTm n :=
  added (appendZero S) (leftPad (scaled S (qnegative c)) one) (succ (length S))

theorem shifted_length (S c : PTm n) : Γ ⊢[PRAAx] length (shifted S c) ≐ succ (length S) :=
  added_length _ _ _

theorem shifted_evaluation (S c z : PTm n) :
    Γ ⊢[PRAAx] evaluate (shifted S c) z ≐ qmul (qsub z c) (evaluate S z) := by
  have hB : Γ ⊢[PRAAx] length (leftPad (scaled S (qnegative c)) one) ≐ succ (length S) :=
    (pad_length _ one).eqTrans
      ((congrAdd (.eqRefl one) (scaled_length S (qnegative c))).eqTrans (by ipra_ring))
  exact (added_evaluation _ _ _ z (append_length S) hB).eqTrans
    ((qadd_congr ((append_evaluation S z).eqTrans (qmul_commutative _ z))
      ((pad_evaluation _ one z).eqTrans (evaluation_linearity S (qnegative c) z))).eqTrans
      (distribute_right z (qnegative c) (evaluate S z)).eqSymm)

/-- The table of `1 + T(X)`, for a table `T` of length `m+1`. -/
def plusOne (T m : PTm n) : PTm n := added (leftPad (singleton qone) m) T (succ m)

theorem plus_one_length (T m : PTm n) : Γ ⊢[PRAAx] length (plusOne T m) ≐ succ m :=
  added_length _ _ _

theorem plus_one_evaluation (T m z : PTm n) (hT : Γ ⊢[PRAAx] length T ≐ succ m) :
    Γ ⊢[PRAAx] evaluate (plusOne T m) z ≐ qadd qone (evaluate T z) := by
  have hPad : Γ ⊢[PRAAx] length (leftPad (singleton qone) m) ≐ succ m :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl m) (singleton_length qone)).eqTrans (by ipra_ring))
  have constant : Γ ⊢[PRAAx] evaluate (leftPad (singleton qone) m) z ≐ qone :=
    (pad_evaluation _ _ _).eqTrans
      ((singleton_evaluation _ _).eqTrans
        (GaussianTranslatedNonconstant.recode_eq _ qone_canonical))
  exact (added_evaluation _ _ _ z hPad hT).eqTrans (qadd_congr constant (.eqRefl _))

/-- The table of `1 + (X - c)·S(X)`. -/
def poleFactor (S c : PTm n) : PTm n := plusOne (shifted S c) (length S)

theorem pole_factor_length (S c : PTm n) :
    Γ ⊢[PRAAx] length (poleFactor S c) ≐ succ (length S) :=
  plus_one_length _ _

theorem pole_factor_evaluation (S c z : PTm n) :
    Γ ⊢[PRAAx] evaluate (poleFactor S c) z ≐ qadd qone (qmul (qsub z c) (evaluate S z)) :=
  (plus_one_evaluation _ _ z (shifted_length S c)).eqTrans
    (qadd_congr (.eqRefl qone) (shifted_evaluation S c z))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerModelCombine
