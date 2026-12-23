import IPRADerivations.Algebra.FiniteSeries.WordTowerGrid
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticPower
import IPRADerivations.Algebra.DividedPowers.RationalCurveSeries

/-! # Rational word tables for a translated curve on a Fourier grid

The comparison involves just one univariate series. Its quadratic
exponential has the required clearing at every odd prime. The same
rational word table works before any common multiplicity is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series series_prefix)
open Coefficients
open WordPacket (towerPacket towerRoot tower_rational_grid)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} {p k c f N D U V H : PTm n}

/-- Take T to be the curve itself, or its rescaling by a unit.
For either case the hypothesis is a single equality of jets. -/
theorem translated_grid_words (S X d L Q K b w T A h : PTm n)
    (valid : Γ ⊢[PRAAx] WordField.valid p c f) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hk : Γ ⊢[PRAAx] le one k) (hc : Γ ⊢[PRAAx] le two c) (hD : Γ ⊢[PRAAx] le one D)
    (size : Γ ⊢[PRAAx] lt (succ (D*c)) N)
    (inv :
      let q := pw p k
      let R := towerPacket p k c f N D U
      Γ ⊢[PRAAx] coeffMul q (D*c) R S U V ≐ coeffUnit q (D*c) R S)
    (hH : Γ ⊢[PRAAx] le two H) (div : Γ ⊢[PRAAx] dvd H (WordField.size p c))
    (fit : Γ ⊢[PRAAx] le L (Q*w))
    (eq :
      let R := towerPacket p k c f N D U
      Γ ⊢[PRAAx] T ≐ scaledRationalSeries p k (D*c) R S X d (series p d A h)) :
    let q := pw p k
    let F := D*c
    let R := towerPacket p k c f N D U
    let Z := towerRoot p k c f N D R S H
    let M := copyMatrix q F Q H w (fourierTable q F R S Q H Z K b)
    Γ ⊢[PRAAx] scaledWords p k F R S X d L (rationalCyclicGrid H d L Q K b w (series p d A h))
      (matrixProduct q F R S d L (w*H) M T) := by
  intro q F R Z M
  ipra_rw [eq] using [subst_scaledWords,subst_matrixProduct]
  exact tower_rational_grid S X d L Q K b w (series p d A h) valid hk hc hD size inv hH div fit
    (series_prefix _ _ _ _ _ _ _ _ _ _ (prime_of_test valid.andE₁) h3 (.eqRefl _))

#print axioms translated_grid_words

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
