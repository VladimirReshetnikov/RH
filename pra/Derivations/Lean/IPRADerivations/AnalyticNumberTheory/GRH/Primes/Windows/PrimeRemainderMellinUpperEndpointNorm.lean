import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerProjection

/-! Transfer the upper-cutoff error of the actual Mellin primitive to
the two corresponding real powers at the original shared clock. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinUpperEndpointNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerPowerIncrement (point)
open GaussianEulerVerticalExponentReference (source)
open GaussianEulerVerticalNativeProjection (argument)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse inverse_bound separated)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open PrimeRemainderMellinDirichletAtom (endpoint)
open PrimeRemainderMellinPowerProjection (power_norm_transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (p B A C D : PTm n) : PTm n := B*((A+C)*unit p+(num 4)*D)
def denominator (p D : PTm n) : PTm n := D*unit p

/-- Bound the actual complex upper-end pair by bounds on its two
real restrictions. The inverse and cutoff weights are the originals. -/
theorem endpoint_norm_from_real_powers (p z R B m a b A C D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hw : Γ ⊢[PRAAx] source (shifted (shifted z B) B) R B a b)
    (hv : Γ ⊢[PRAAx] source (shifted z B) R B a b)
    (up : Γ ⊢[PRAAx] bounded (point p (argument (shifted (shifted z B) B)) B a b) A D)
    (low : Γ ⊢[PRAAx] bounded (point p (argument (shifted z B)) B a b) C D) :
    Γ ⊢[PRAAx] bounded (endpoint p z B m a b) (numerator p B A C D) (denominator p D) := by
  let U := unit p
  let P := denominator p D
  let y := shifted z B
  let X := point p (shifted y B) B a b
  let Y := point p y B a b
  let Q := qmul (inverse y B) X
  let W := qmul (inverse z B) Y
  let r := radiusPoint one m
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _ hD (unit_positive p)
  have invSmall := bounded_radius_mono_den (le_refl one) hm (radius_bounded one m hm)
  have top := bounded_product_one_left hP (inverse_bound y B s')
    (power_norm_transfer p (shifted y B) R B a b A D hw hD up)
  have bottom := bounded_product_one_left hP (inverse_bound z B s)
    (power_norm_transfer p y R B a b C D hv hD low)
  have normal : Γ ⊢[PRAAx] bounded (qmul r Q) (B*(A*U+two*D)) P :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left hP invSmall top)
  have both := GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ hP normal bottom
  exact bound_congr (.eqRefl _) (by dsimp only [numerator,U]; ipra_ring) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinUpperEndpointNorm
