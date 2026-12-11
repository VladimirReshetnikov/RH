import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairReciprocalWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquareDirichletChart

/-! The occupied square box uses three copies of the original shifted
Dirichlet row. The scale still uses the undoubled pair exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxPrefixWeights

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEulerPositiveScalingConstant (nameF data inverseF)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyF multiplyData subst_multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_at)
open GaussianRationalMetric (distanceBounded)
open TwistSquareDirichletChart (pairNumerator prefixNumerator doubled_data_at)
open TwistSquarePairBox (boxSize scaleAt commonAt leftAt rightAt)
open TwistSquarePairIndex (pairSize backward leftIndex rightIndex)
open TwistSquarePairReciprocalWeights (pairF pairData tripleF tripleData occupied_box_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev prefixWeightF : PR 2 := multiplyF nameF tripleF

/-- The original scale name and the three reciprocal prefix rows. -/
def prefixWeightData (k s g u v : PTm n) : PTm n :=
  multiplyData nameF tripleF (data (pairNumerator k) (two*k) s one)
    (tripleData (shifted prefixNumerator (two*k)) (two*k) g u v)

ipra_subst prefixWeightData

/-- An occupied address carries the original pair name and its complete
normalized box weight at the original prefix data. -/
theorem occupied_prefix_weight (k N j : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    let i := backward N j
    let R := two*N
    Γ ⊢[PRAAx] crossEquivalent pairF prefixWeightF
      (pairData (pairNumerator k) (two*k) (leftIndex N i) (rightIndex N i))
      (prefixWeightData k (scaleAt R j) (commonAt R j) (leftAt R j) (rightAt R j)) := by
  intro i R
  let z := pairNumerator k
  let c := data z (two*k) (scaleAt R j) one
  have old := occupied_box_weight z (two*k) N j (Common.one_le_two_mul k hk) hN hj inside
  refine cross_data_congr _ _ _ _ _ _ (.eqRefl _) ?_ old
  unfold prefixWeightData tripleData pairData
  ipra_congr (multiplyData nameF tripleF (var 0)
    (multiplyData inverseF pairF (var 1) (multiplyData inverseF inverseF (var 2) (var 3))) : PTm 4)
    with [Prf.eqRefl (Γ := Γ) (Ax := PRAAx) c, doubled_data_at k (commonAt R j) hk,
      doubled_data_at k (leftAt R j) hk, doubled_data_at k (rightAt R j) hk] using [subst_multiplyData]

theorem occupied_prefix_observations (p q k N j : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le one N)
    (hj : Γ ⊢[PRAAx] lt j (boxSize N))
    (inside : Γ ⊢[PRAAx] lt (backward N j) (pairSize N)) :
    let i := backward N j
    let R := two*N
    Γ ⊢[PRAAx] distanceBounded
      (ap2 pairF p (pairData (pairNumerator k) (two*k) (leftIndex N i) (rightIndex N i)))
      (ap2 prefixWeightF q (prefixWeightData k (scaleAt R j) (commonAt R j) (leftAt R j) (rightAt R j)))
      (unit p+unit q) (unit p*unit q) :=
  cross_at _ _ _ _ p q (occupied_prefix_weight k N j hk hN hj inside)

#print axioms occupied_prefix_weight
#print axioms occupied_prefix_observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareBoxPrefixWeights
