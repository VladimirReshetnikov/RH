import IPRADerivations.Algebra.DividedPowers.SepticGridInput
import IPRADerivations.Algebra.FiniteSeries.InertCyclicGrid
import IPRADerivations.Algebra.FiniteSeries.RationalPrefactorPower

/-! # Powers of the septic Fourier product at period p² − 1

Compute rational coordinates before choosing an extension and an
orbit. A single integral prefactor can serve every retained word. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)
open LeanProofs.IPRA.PTm (num)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def septicGrid (p : ℕ) (d L t K a w : PTm n) :=
  rationalCyclicGrid (p*p-1) (inertDegree (num p)) d L t K a w (septicRationalSeries d)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
  [PackedMonicCoefficients] [UnitReduction]

theorem septic_grid_power {p₀ : ℕ} (hp : p₀.Prime) (h3 : 3 ≤ p₀)
    (k F R S Z X d L t K a w A r e j : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p₀) k) F)) (fit : Γ ⊢[PRAAx] le L (t*w))
    (hA : Γ ⊢[PRAAx] coefficients (num p₀) A (wordBlock d L))
    (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] word d L e j) (hj : Γ ⊢[PRAAx] le j d) :
    let p := (num p₀ : PTm n)
    let q := pw p k
    let m := inertDegree p
    let V := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let Y := scaledRationalSeries p k F R S X d (septicRationalSeries d)
    let B := matrixProduct q F R S d L (w*m) V Y
    let C := integralWordTable p k F R S X d L A
    let W := wordDilation q F d L p (wordTable d L q F C)
    let N := wordLength d L
    let P := jetMul q F R S N W (jetPower q F R S N B r)
    let value := wordPowerRead d L (rationalWordTable d L A) (septicGrid p₀ d L t K a w) r e j
    (Γ ⊢[PRAAx] orbitSeed p k F R S Z m) →
    (Γ ⊢[PRAAx] scaledEntry p k F R S X j value (entry P (wordIndex d L e j))) := by
  intro p q m V Y B C W N P value orbit
  have prime := num_prime (Γ := Γ) hp
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  refine integral_word_power_read p k F R S X d L A _ B r e j prime hq hF hR hA ?_ hr hw hj
  exact inert_cyclic_grid hp k F R S Z X d L t K a w _ hk hF hR fit orbit
    (septic_grid_prefix _ _ _ _ _ _ _ prime (num_le h3))

#print axioms septic_grid_power

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
