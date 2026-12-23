import IPRADerivations.Algebra.DividedPowers.TranslatedRescale
import IPRADerivations.Algebra.FiniteSeries.ScaledArgumentUnit
import IPRADerivations.Algebra.FiniteSeries.JetRescaleLinear
import IPRADerivations.Algebra.FiniteSeries.RescaleIteration
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Read an inverse-normalized translated Fourier product

The rational table B uses multiplier one. The translated jet has a
change of variable z whose g-th power is b. In degree g*j the combined
rational denominator is (c^g*b)^j for the natural Fourier denominator c. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.RationalNaturalFractions (unitWeight)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse prime_power_inverse prime_not_dvd_power prime_not_dvd_mul)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] [UnitReduction] {Γ : List (Fm PTm 1)}

theorem translated_fourier_block
    (p F R S X D U d L l h Q H Z K w c A B r e z u T g b j y : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (fit : Γ ⊢[PRAAx] le L (Q*w)) (ha : Γ ⊢[PRAAx] coefficients p A (wordBlock d L))
    (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] word d L e d)
    (hc : Γ ⊢[PRAAx] neg (dvd p c)) (hb : Γ ⊢[PRAAx] neg (dvd p b)) :
    let k := d+d
    let q := pw p k
    let a := primePowerInverse p k c
    let M := fun s => copyMatrix q F Q H w (fourierTable q F R S Q H Z K s)
    let C := integralWordTable p k F R S X d L A
    let v := coeffMul q F R S (coeffScalar q F R S a) u
    let C' := wordPreimage q F R S d L v (wordTable d L q F C)
    let W := copyWeights H w (constantWeights H r)
    let Y := curveProgram (matrixProgram q F R S d L (M a)) p k F R S X d L l h (var 0)
    let P := residualProduct Y q F R S p d L C' (w*H) W (var 0)
    let raw := wordPowerRead d L (rationalWordTable d L A) B r e d
    (Γ ⊢[PRAAx] scaledWords p k F R S X d L B (matrixProduct q F R S d L (w*H) (M one) T)) →
    (Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) →
    (Γ ⊢[PRAAx] coeffMul q F R S u z ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] jetRescale q F R S (succ d) z (curveSeries p k F R S X d l h) ≐ T) →
    (Γ ⊢[PRAAx] coeffPower q F R S z g ≐ coeffScalar q F R S b) →
    (Γ ⊢[PRAAx] (d ≐ g*j ⋏ y ≐ unitWeight raw (pw (pw c g * b) j)) ⋎
      (raw ≐ scalarZero ⋏ y ≐ scalarZero)) →
    (Γ ⊢[PRAAx] blockAgreement p d F R S D X U y (entry P (wordIndex d L e d))) := by
  intro k q a M C v C' W Y P raw grid root inv eq power value
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have norm := prime_power_inverse p k c hp hk hc
  have seed := fourier_scaled_words p k F R S X d L Q H Z K w a c B T hq hF hR fit norm grid
  have pair := scaled_argument_unit q F R S a c u z g b hq hF hR norm inv power
  have away := prime_not_dvd_mul hp (prime_not_dvd_power p c g hp hc) hb
  have pos : Γ ⊢[PRAAx] le one (pw c g * b) := OrderTactics.one_le_of_ne_zero
    (.impI (away.wk.impE ((rem_of_eq Prf.hyp0).eqTrans (rem_zero p))))
  let s := coeffScalar q F R S c
  refine translated_matrix_rescaled_block p F R S X D U d L l h H w (M a) A B r e
    (coeffMul q F R S s z) v (jetRescale q F R S (succ d) s T) g (pw c g * b) j y
    hp hd hD hF hR ha seed hr hw pos away root pair.andE₁ ?_ pair.andE₂ value
  exact (jet_rescale_comp _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (jet_rescale_congr _ _ _ _ _ (.eqRefl _) eq)

#print axioms translated_fourier_block

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
