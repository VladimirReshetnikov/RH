import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorMixedOverlap

/-!
# The truncation of the anchor germ from a high degree to a low one: the factorial tail

`AnchorMixedOverlap.germClose κ K d ρ S E` asks `|E_K(κw) − E_d(κw)| ≤ 1/E` on `|w| ≤ ρ/S`
(`E_j(q) = ∑_{i ≤ j} q^i/i!`). The base-2 truncation of `AnchorGermTruncation.truncation_tail` loses
only `1/2` per degree, which is not enough at the degree `d' = ⌊k/5⌋ ∸ 1` of the continuation. The
exponential series has the remainder of `AnchorGermTable.anchor_truncation`
(`GaussianExponentialRationalRadiusTail.finite_remainder`): with `|κ| ≤ U/V`,

  `|E_K(κw) − E_d(κw)| ≤ 2·(Uρ/(VS))^(d+1)/(d+1)!`   if `d ≤ K` and `2·Uρ/(VS) ≤ d+2`.

The base per degree is `(d+1)·VS/(Uρ)`, which grows with the degree: the tail is below any
prescribed `2^(−c·d)` once `d` is large against `|κ|·ρ/S`.

Proved here, as object derivations for free terms:

* `tail_point`: the displayed remainder at one point, in the form `≤ 1/E` under the guard
  `2·(Uρ)^(d+1)·E ≤ (VS)^(d+1)·(d+1)!`;
* `germ_close_of_tail`: `germClose κ K d ρ S E` from `1 ≤ S, V, E`, `|κ| ≤ U/V`, `d ≤ K`, the ratio
  `2·Uρ ≤ VS·(d+2)` and the guard;
* `mixed_overlap_of_tails`: **the mixed-degree change of centre from the factorial tails.** With
  the constants `lam' = lam·E_K(κ/2)`, `K = anchorDegree R q`, `1 ≤ R`, `|κ| ≤ R`, `|κ| ≤ U/V`,
  `|lam'|, |lam| ≤ Λ`, `1 ≤ Λ`, `d', d ≤ K`, `Λ·2^(e+2) ≤ 2^q`, and the ratios and guards at the new
  centre (`ρ/S = 1/8`, degree `d'`) and at the old one (`ρ/S = 10/16`, degree `d`),

      `chartOverlap (lam'·anchorGerm κ d') (lam·anchorGerm κ d) e`.

  The same-degree change of centre is `AnchorGermOverlap.anchor_overlap`.

Not proved here: the ratios and the two guards

  `2·U^(d'+1)·Λ·2^(e+2) ≤ (8V)^(d'+1)·(d'+1)!`,   `2·(10U)^(d+1)·Λ·2^(e+2) ≤ (16V)^(d+1)·(d+1)!`

are hypotheses (named arguments), as are `d', d ≤ K`, `Λ·2^(e+2) ≤ 2^q` and the bounds of `κ`, `lam`,
`lam'`. They are relations between the demand, the degree and the size of `κ`, of the kind of the
degree relations of `PoleSumFactor.polarSide`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPolynomialExponential (scalarBody factorial_positive)
open GaussianRationalReciprocal (bounded_product)
open FinitePolePilotTransfer (chartOverlap)
open AnchorGermTable (anchorGerm subst_anchorGerm anchor_evaluation anchor_truncation)
open AnchorGermOverlap (stepConstant anchorDegree anchor_overlap)
open AnchorMixedOverlap (germClose anchor_mixed_overlap_exact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The tail at one point -/

/-- `|E_K(κw) − E_d(κw)| ≤ 1/E` at a point `|w| ≤ ρ/S`, if `|κ| ≤ U/V`, `d ≤ K`,
`2·Uρ ≤ VS·(d+2)` and `2·(Uρ)^(d+1)·E ≤ (VS)^(d+1)·(d+1)!`. -/
theorem tail_point (κ K d ρ S U V E w : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hE : Γ ⊢[PRAAx] le one E) (hκ : Γ ⊢[PRAAx] bounded κ U V) (hd : Γ ⊢[PRAAx] le d K)
    (ratio : Γ ⊢[PRAAx] le (two*(U*ρ)) ((V*S)*succ (succ d)))
    (guard : Γ ⊢[PRAAx] le (two*pw (U*ρ) (succ d)*E) (pw (V*S) (succ d)*Products.fact (succ d)))
    (hw : Γ ⊢[PRAAx] bounded w ρ S) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (anchorGerm κ K) w) (evaluate (anchorGerm κ d) w) one E := by
  have hVS := positive_product _ _ hV hS
  have hden : Γ ⊢[PRAAx] le one (pw (V*S) (succ d)*Products.fact (succ d)) :=
    positive_product _ _ (pw_one_le hVS _) (factorial_positive _)
  have index : Γ ⊢[PRAAx] evaluate (anchorGerm κ (d+monus K d)) w ≐ evaluate (anchorGerm κ K) w :=
    (anchor_evaluation κ (d+monus K d) w).eqTrans
      ((GaussianRationalFiniteSum.sum_index_congr scalarBody (congrSucc (eq_add_of_le hd).eqSymm)
        (.eqRefl _)).eqTrans (anchor_evaluation κ K w).eqSymm)
  exact distance_congr index (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hden hE (le_congr (.eqRefl _) (one_mul _).eqSymm guard)
      (anchor_truncation κ d (monus K d) w (U*ρ) (V*S) hVS
        (bounded_product κ w U V ρ S hV hS hκ hw) ratio))

/-- **The factorial tail on a disk.** -/
theorem germ_close_of_tail (κ K d ρ S U V E : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hV : Γ ⊢[PRAAx] le one V) (hE : Γ ⊢[PRAAx] le one E) (hκ : Γ ⊢[PRAAx] bounded κ U V)
    (hd : Γ ⊢[PRAAx] le d K)
    (ratio : Γ ⊢[PRAAx] le (two*(U*ρ)) ((V*S)*succ (succ d)))
    (guard : Γ ⊢[PRAAx] le (two*pw (U*ρ) (succ d)*E) (pw (V*S) (succ d)*Products.fact (succ d))) :
    Γ ⊢[PRAAx] germClose κ K d ρ S E := by
  unfold germClose
  ipra_enter [hw] with [hS, hV, hE, hκ, hd, ratio, guard] using [subst_bounded, subst_anchorGerm,
    PTm.subst_num]
  exact tail_point _ _ _ _ _ _ _ _ (var 0) hS hV hE hκ hd ratio guard hw

/-! ### The mixed-degree change of centre -/

/-- **The mixed-degree change of centre from the factorial tails**, for exactly compatible
constants and the common degree `K = anchorDegree R q`. -/
theorem mixed_overlap_of_tails (κ d' d lam' lam Λ R U V e q : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hκR : Γ ⊢[PRAAx] bounded κ R one)
    (hV : Γ ⊢[PRAAx] le one V) (hκ : Γ ⊢[PRAAx] bounded κ U V)
    (hΛ : Γ ⊢[PRAAx] le one Λ)
    (hlam' : Γ ⊢[PRAAx] bounded lam' Λ one) (hlam : Γ ⊢[PRAAx] bounded lam Λ one)
    (compat : Γ ⊢[PRAAx] lam' ≐ qmul lam (stepConstant κ (anchorDegree R q)))
    (hd' : Γ ⊢[PRAAx] le d' (anchorDegree R q)) (hd : Γ ⊢[PRAAx] le d (anchorDegree R q))
    (ratio' : Γ ⊢[PRAAx] le (two*(U*one)) ((V*num 8)*succ (succ d')))
    (ratio : Γ ⊢[PRAAx] le (two*(U*num 10)) ((V*num 16)*succ (succ d)))
    (guard' : Γ ⊢[PRAAx] le (two*pw (U*one) (succ d')*(Λ*unit (succ (succ e))))
      (pw (V*num 8) (succ d')*Products.fact (succ d')))
    (guard : Γ ⊢[PRAAx] le (two*pw (U*num 10) (succ d)*(Λ*unit (succ (succ e))))
      (pw (V*num 16) (succ d)*Products.fact (succ d)))
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ e))) (unit q)) :
    Γ ⊢[PRAAx] chartOverlap (scaled (anchorGerm κ d') lam') (scaled (anchorGerm κ d) lam) e := by
  have hE := positive_product _ _ hΛ (unit_positive (Γ := Γ) (succ (succ e)))
  have h8 : Γ ⊢[PRAAx] le one (num 8) := by ipra_le!
  have h16 : Γ ⊢[PRAAx] le one (num 16) := by ipra_le!
  exact anchor_mixed_overlap_exact κ (anchorDegree R q) d' d lam' lam Λ R e q hΛ hκR hlam' hlam compat
    (anchor_overlap κ R q hR hκR) hq
    (germ_close_of_tail κ _ d' one (num 8) U V _ h8 hV hE hκ hd' ratio' guard')
    (germ_close_of_tail κ _ d (num 10) (num 16) U V _ h16 hV hE hκ hd ratio guard)

#print axioms germ_close_of_tail
#print axioms mixed_overlap_of_tails

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedTail
