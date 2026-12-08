import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Named.GaussianBarnesCanonicalNamedHyperfactorialBarnesStep
import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Recurrence.GaussianBarnesCanonicalHyperfactorialRecurrence
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The original named hyperfactorial unit recurrence on certified charts

At both inputs the Barnes value has a certified reciprocal. The two
pole-free Gamma chart certificates identify the multiplier in the
Barnes recurrence with the actual exponential of the original named
Euler logarithm of Gamma. Cancelling the shifted Barnes value gives
`H(z+1)=H(z)exp(z Log z)` for the actual named hyperfactorial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedHyperfactorialRecurrence

open_ipra
open GaussianBarnesCanonicalNamedHyperfactorial
  (source nameF data regular cleared_relation powerF powerData power_regular barnes_regular)
open GaussianBarnesCanonicalNamedHyperfactorialPowerStep
  (stepPowerF stepPowerData step_power_regular gammaPowerF gammaPowerData pairData numerator_step)
open GaussianBarnesCanonicalNamedHyperfactorialBarnesStep (gammaSource denominatorF denominatorData denominator_step)
open GaussianBarnesCanonicalOrdinaryUpperGrowth (valueData)
open GaussianEulerNamedShiftInput (shiftF shiftData)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "M" => multiplyF
local notation "Md" => multiplyData
local notation "G" => GaussianBarnesCanonicalOrdinaryUpperGrowth.nameF

def stepF (f : PR 2) : PR 2 := M (nameF f) (stepPowerF f)
def stepData (f : PR 2) (x m R h : PTm n) : PTm n :=
  Md (nameF f) (stepPowerF f) (data f x m R h) (stepPowerData f x m R)

theorem recurrence (f : PR 2) (x m R S h k E : PTm n) (hf : Γ ⊢[PRAAx] source f x m R h)
    (hs : Γ ⊢[PRAAx] source (shiftF f) (shiftData x) m S k)
    (hg : Γ ⊢[PRAAx] gammaSource f x R E) :
    Γ ⊢[PRAAx] crossEquivalent (nameF (shiftF f)) (stepF f) (data (shiftF f) (shiftData x) m S k)
      (stepData f x m R h) := by
  let sf := shiftF f
  let sx := shiftData x
  have hu := barnes_regular sf sx m S hs.andE₁
  have hClear := cleared_relation f x m R h hf
  have hClearNext := cleared_relation sf sx m S k hs
  have hDen := denominator_step f x m R S E hf.andE₁ hs.andE₁ hg
  have hNum := numerator_step f x m R S hf.andE₁ hs.andE₁.andE₂
  have hInv := GaussianNameReciprocal.product_one (G sf) k (valueData sx S) hu hs.andE₂
  dsimp only [GaussianBarnesCanonicalNamedHyperfactorial.productData] at hClear hClearNext
  dsimp only [denominatorF, denominatorData] at hDen
  dsimp only [GaussianBarnesCanonicalNamedHyperfactorialPowerStep.shiftedPowerData, pairData] at hNum
  dsimp only [stepF, stepData]
  ipra_name_ring with [regular f x m R h hf, regular sf sx m S k hs,
    step_power_regular f x m R hf.andE₁, barnes_regular f x m R hf.andE₁, hu,
    GaussianLogGammaEulerNamedExponential.name_regular f x m R hf.andE₁,
    power_regular f x m R hf.andE₁,
    GaussianNameReciprocal.name_fast (G sf) k (valueData sx S) hu hs.andE₂,
    hClear, hClearNext, hDen, hNum, hInv]

theorem actual_original_named_Barnes_hyperfactorial_unit_recurrence_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
      (let x := var 0; let m := var 1; let R := var 2; let S := var 3
       let h := var 4; let k := var 5; let E := var 6
       source f x m R h ⟶ source (shiftF f) (shiftData x) m S k ⟶ gammaSource f x R E ⟶
         crossEquivalent (nameF (shiftF f)) (stepF f) (data (shiftF f) (shiftData x) m S k) (stepData f x m R h)) :=
  closeUniv 7 (.impI (.impI (.impI (recurrence f _ _ _ _ _ _ _ Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedHyperfactorialRecurrence
