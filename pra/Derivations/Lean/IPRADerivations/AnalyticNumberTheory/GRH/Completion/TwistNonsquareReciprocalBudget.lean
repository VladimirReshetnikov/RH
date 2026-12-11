import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistReciprocalEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareFactorBoxSum
import IPRADerivations.Core.OrderTactics

/-!
# The original reciprocal product at exponent 1 + 1/(2k)

The two-index positive product over the full rectangle factors into
the square of one finite reciprocal prefix. The common row clock
charges the same finite correction as the original reciprocal series.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistNonsquareReciprocalBudget

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode normSq_one)
open GaussianRootAlgebra (re_one im_one)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded)
open GaussianRationalAxisMajorant (dominates dominates_congr product_dominated)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open TwistReciprocalEnvelope (reciprocalRows reciprocalData majorantRows majorantData row_dominated majorant_prefix_budget)
open TwistSquareFactorBoxSum (productBody productData product_at sum_product_box)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source (k : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source oneCode one (two*k) (two*k) := by
  have hB := Common.one_le_two_mul k hk
  have disk : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded oneCode (one*(two*k)) := by
    exact le_congr ((Common.mul_one_right one).eqTrans normSq_one.eqSymm) (by ipra_ring) (sq_le_sq hB)
  have gap : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.realLower oneCode (two*k) (two*k) := by
    refine zle_of_toZ zero ?_
    simp only [ZT.toZ_ofNat, re_one, ZT.toZ_mul, Q.mk_zero, map_zero]
    ring
  exact .andI (.andI hB (.andI (.andI hB disk) gap)) (le_refl one)

private theorem numerator_real : Γ ⊢[PRAAx] ZT.eq
    (ComplexLogarithmRemainder.im (oneCode : PTm n)) (ZT.ofNat zero) := by
  apply ZT.derive
  simp [im_one, ZT.toZ_ofNat]

def baseData (p k : PTm n) : PTm n := reciprocalData p oneCode one (two*k) (two*k)
def envelopeData (p k : PTm n) : PTm n := majorantData p oneCode one (two*k) (two*k)

def rawProductRows : PTm 2 := productBody reciprocalRows reciprocalRows
def positiveProductRows : PTm 2 := productBody majorantRows majorantRows

def rawProductData (p k N : PTm n) : PTm n := productData N (baseData p k) (baseData p k)
def positiveProductData (p k N : PTm n) : PTm n := productData N (envelopeData p k) (envelopeData p k)

ipra_subst baseData
ipra_subst envelopeData
ipra_subst rawProductData
ipra_subst positiveProductData

theorem product_row_majorized (p k N i : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] dominates (inst2 rawProductRows i (rawProductData p k N))
      (inst2 positiveProductRows i (positiveProductData p k N)) := by
  have hs := source k hk
  have left := row_dominated p oneCode one (two*k) (two*k) (quo i N) hs numerator_real
  have right := row_dominated p oneCode one (two*k) (two*k) (rem i N) hs numerator_real
  exact dominates_congr (product_at reciprocalRows reciprocalRows N (baseData p k) (baseData p k) i).eqSymm
    (product_at majorantRows majorantRows N (envelopeData p k) (envelopeData p k) i).eqSymm
    (product_dominated _ _ _ _ left right)

theorem positive_product_bound (p k N : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (num 5*N) (unit p)) :
    Γ ⊢[PRAAx] bounded (sum positiveProductRows (N*N) (positiveProductData p k N))
      ((two*(one+two*k))*(two*(one+two*k))) one := by
  let x := envelopeData p k
  let A := two*(one+two*k)
  have original := majorant_prefix_budget p N oneCode one (two*k) (two*k) (source k hk) hN
  have factor : Γ ⊢[PRAAx] bounded (sum majorantRows N x) A one := by
    refine bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one) ?_ original
    ipra_le! with [hp] using [A]
  exact bound_congr (sum_product_box majorantRows majorantRows N N x x hN).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one factor factor)

#print axioms product_row_majorized
#print axioms positive_product_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistNonsquareReciprocalBudget
