import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Recurrence.GaussianBarnesCanonicalHyperfactorialBarnesStep
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The unit recurrence of the original positive rational hyperfactorial

The numerator advances by `Gamma(z) exp(z Log z)` and the Barnes
denominator advances by the same Gamma name. The exact cleared
identities and the certified inverse of the shifted Barnes value give
`H(z+1) = H(z) exp(z Log z)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalHyperfactorialRecurrence

open_ipra
open GaussianBarnesCanonicalHyperfactorial
  (nameF data barnesData barnes_regular barnes_apart height regular cleared_relation powerF powerData power_regular)
open GaussianBarnesCanonicalHyperfactorialPowerStep
  (stepPowerF stepPowerData step_power_regular gammaPowerF gammaPowerData gamma_power_regular pairData numerator_step)
open GaussianBarnesCanonicalHyperfactorialBarnesStep (denominatorF denominatorData denominator_step)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "M" => multiplyF
local notation "Md" => multiplyData
local notation "G" => GaussianBarnesCanonicalValue.nameF

abbrev stepF : PR 2 := M nameF stepPowerF
def stepData (A B : PTm n) : PTm n := Md nameF stepPowerF (data A B) (stepPowerData A B)

theorem regroup (f g h k : PR 2) (x y u v : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hu : Γ ⊢[PRAAx] pointCN h u) (hv : Γ ⊢[PRAAx] pointCN k v) :
    Γ ⊢[PRAAx] crossEquivalent (M (M f g) (M h k)) (M (M f h) (M k g))
      (Md (M f g) (M h k) (Md f g x y) (Md h k u v))
      (Md (M f h) (M k g) (Md f h x u) (Md k g v y)) := by
  ipra_name_ring with [hx, hy, hu, hv]

theorem cancel_right (f g h : PR 2) (x y z s : PTm n)
    (hx : Γ ⊢[PRAAx] pointCN f x) (hy : Γ ⊢[PRAAx] pointCN g y)
    (hz : Γ ⊢[PRAAx] pointCN h z) (ha : Γ ⊢[PRAAx] GaussianNameReciprocal.apart h s z)
    (he : Γ ⊢[PRAAx] crossEquivalent (M f h) (M g h) (Md f h x z) (Md g h y z)) :
    Γ ⊢[PRAAx] crossEquivalent f g x y := by
  ipra_name_ring with [hx, hy, hz, GaussianNameReciprocal.name_fast h s z hz ha,
    GaussianNameReciprocal.product_one h s z hz ha, he]

theorem recurrence (A B : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent nameF stepF (data (A+B) B) (stepData A B) := by
  have hNext := le_trans hA (le_add_right A B)
  have hClear := cleared_relation A B hA hB
  have hClearNext := cleared_relation (A+B) B hNext hB
  have hDen := denominator_step A B hA hB
  have hNum := numerator_step A B hA hB
  have hInv := GaussianNameReciprocal.product_one G (height (A+B) B) (barnesData (A+B) B)
    (barnes_regular (A+B) B hB) (barnes_apart (A+B) B hNext hB)
  dsimp only [GaussianBarnesCanonicalHyperfactorial.productData] at hClear hClearNext
  dsimp only [denominatorData] at hDen
  dsimp only [GaussianBarnesCanonicalHyperfactorialPowerStep.shiftedPowerData, pairData] at hNum
  dsimp only [stepData]
  ipra_name_ring with [regular A B hA hB, regular (A+B) B hNext hB,
    step_power_regular A B hA hB, barnes_regular A B hB, barnes_regular (A+B) B hB,
    gamma_power_regular A B hA hB, power_regular A B hA hB,
    GaussianNameReciprocal.name_fast G (height (A+B) B) (barnesData (A+B) B)
      (barnes_regular (A+B) B hB) (barnes_apart (A+B) B hNext hB),
    hClear, hClearNext, hDen, hNum, hInv]

theorem actual_original_Barnes_hyperfactorial_unit_recurrence_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (let A := var 0; let B := var 1
     le one A ⟶ le one B ⟶ crossEquivalent nameF stepF (data (A+B) B) (stepData A B)) :=
  closeUniv 2 (.impI (.impI (recurrence _ _ Prf.hyp0.wk Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalHyperfactorialRecurrence
