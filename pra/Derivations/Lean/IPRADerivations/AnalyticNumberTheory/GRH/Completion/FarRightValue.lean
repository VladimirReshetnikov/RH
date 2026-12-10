import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ReferenceModelAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# The far-right identity at one point, for values

Reference: `New/Reduction/Zeros/PrimeError.lean`, lines 322–351
(`LSeries_lambdaKResidueClass_eq_add_logDerivMean`: `Σ λ(n) n^{-s} = s/(φ(s − 1)) + G_q(s)` for
`Re s > 1`) and lines 353–393 (`integral_primeRemainder`: the transform of the remainder is
`(G_q(s)/s − c_q)/(s − 1)`); `Lib/Analytic/Landau.lean`, line 229 (`Ψ(s) = K/(s − β) − Φ(s)`) and
line 230 (`far_right`: `Ψ = F` far to the right).

Notation of `ReferenceModelAlgebra`: `referenceValue K β κ f Su St s = K/(s − β) − (G/s − κ)/(s − 1)`
with `G = ((St − Su) − 1)/f`. Two further terms:

* `explicitPart K β κ f s = K/(s − β) + (1/f)·(1/(s − 1))² + κ/(s − 1)`: the transforms of the three
  explicit parts `K·e^{(β−1)v}`, `v/φ` and `c_q` of the positive density `K·e^{(β−1)v} − R_q(e^v)`;
* `windowSide K β κ f s Q = explicitPart K β κ f s − Q`: the window side, `Q` the transform of the
  prime part `Σ_{n ≤ e^v} λ(n)(1/n − e^{-v})` (in the finite tree: the Mellin prime quadrature).

Results (arbitrary terms, arbitrary context):

* `reference_value_far`: from `s·(1/s) ≐ 1` and `(s − 1)·(1/(s − 1)) ≐ 1`,

      `referenceValue K β κ f Su St s
          ≐ explicitPart K β κ f s − (1/f)·((1/s)·(1/(s − 1)))·((St − Su) + 1/(s − 1))`.

  This is the reference identity read backwards: `(St − Su) + 1/(s − 1)` is the root-sum form of
  `φ·(s/(φ(s − 1)) + G_q(s)) = Σ_ψ (L'/L(s, ψχ_K) − L'/L(s, ψ))`. The constants `K`, `β`, `κ` occur
  identically on both sides; `f·(1/f) ≐ 1` is not used.
* `far_right_value`: if `f·Q` is within `e/D` of `I·((Cu + P) − Ct)` (the window quadrature against
  the logarithmic derivatives: `Cu`, `Ct` the sums of `−C'/C` over the nonprincipal untwisted and
  over the twisted tables, `P` the principal Dirichlet name), `Cu` is within `εu/D` of `−Su₁`, `P`
  within `εp/D` of `1/(s − 1) − Sp`, `Ct` within `εt/D` of `−St`, and `I ≐ (1/s)·(1/(s − 1))`,
  `|I| ≤ A`, `|1/f| ≤ C`, then

      `|referenceValue K β κ f (Su₁ + Sp) St s − windowSide K β κ f s Q|
          ≤ C·(e + A·(εu + εp + εt))/D`.

Not proved here (named hypotheses of `far_right_value`): the three reciprocal identities, the
canonical form of `Q`, the equation for `I`, the two bounds, and the four distances.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open ReferenceModelAlgebra (logMean continued referenceValue corrected_transform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The terms -/

/-- `K/(s − β) + (1/f)·(1/(s − 1))² + κ/(s − 1)`. -/
def explicitPart (K β κ f s : PTm n) : PTm n :=
  qadd (qadd (qmul K (reciprocal (qsub s β)))
    (qmul (reciprocal f) (qmul (reciprocal (qsub s qone)) (reciprocal (qsub s qone)))))
    (qmul κ (reciprocal (qsub s qone)))

/-- `(1/f)·((1/s)·(1/(s − 1)))·N`: the transform of the prime part with numerator `N`. -/
def transformValue (f s N : PTm n) : PTm n :=
  qmul (reciprocal f) (qmul (qmul (reciprocal s) (reciprocal (qsub s qone))) N)

/-- The window side: the explicit part minus the transform `Q` of the prime part. -/
def windowSide (K β κ f s Q : PTm n) : PTm n := qsub (explicitPart K β κ f s) Q

ipra_subst explicitPart
ipra_subst transformValue
ipra_subst windowSide

/-! ### The model as explicit part minus transform -/

private theorem numerator_step (s g u M : PTm n)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) u ≐ qone) :
    Γ ⊢[PRAAx] qadd (qmul s (qmul g u)) (qmul (qsub M qone) g) ≐ qmul g (qadd M u) := by
  have e1 : Γ ⊢[PRAAx] qadd (qmul s (qmul g u)) (qmul (qsub M qone) g) ≐
      qadd (qmul g (qadd M u)) (qmul g (qsub (qmul (qsub s qone) u) qone)) := by
    clear h1; ipra_gauss_eq
  have e3 : Γ ⊢[PRAAx] qadd (qmul g (qadd M u)) (qmul g (qsub qone qone)) ≐ qmul g (qadd M u) := by
    clear h1 e1; ipra_gauss_eq
  exact e1.eqTrans ((qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _)
    (qsub_congr h1 (.eqRefl _)))).eqTrans e3)

private theorem regroup (P g u v κ N : PTm n) :
    Γ ⊢[PRAAx] qsub P (qsub (qsub (qmul (qmul g N) (qmul v u)) (qmul g (qmul u u))) (qmul κ u)) ≐
      qsub (qadd (qadd P (qmul g (qmul u u))) (qmul κ u)) (qmul g (qmul (qmul v u) N)) := by
  ipra_gauss_eq

/-- **The reference formula with the transform of the prime part displayed**, for `s ≠ 0`,
`s ≠ 1`. -/
theorem reference_value_far (K β κ f Su St s : PTm n)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone) :
    Γ ⊢[PRAAx] referenceValue K β κ f Su St s ≐
      qsub (explicitPart K β κ f s)
        (transformValue f s (qadd (qsub St Su) (reciprocal (qsub s qone)))) := by
  have ct := corrected_transform f s (logMean f Su St) κ hs
  have num := numerator_step s (reciprocal f) (reciprocal (qsub s qone)) (qsub St Su) h1
  exact (qsub_congr (.eqRefl (qmul K (reciprocal (qsub s β))))
      (ct.eqSymm.eqTrans (qsub_congr (qsub_congr (qmul_congr num (.eqRefl _)) (.eqRefl _))
        (.eqRefl _)))).eqTrans
    (regroup (qmul K (reciprocal (qsub s β))) (reciprocal f) (reciprocal (qsub s qone))
      (reciprocal s) κ (qadd (qsub St Su) (reciprocal (qsub s qone))))

/-! ### The distance at one point -/

private theorem numerator_regroup (Su₁ Sp St u : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qnegative Su₁) (qsub u Sp)) (qnegative St) ≐
      qadd (qsub St (qadd Su₁ Sp)) u := by
  ipra_gauss_eq

/-- **The far-right identity at one point.** The reference model with the untwisted value
`Su₁ + Sp` and the twisted value `St` is within `C·(e + A·(εu + εp + εt))/D` of the window side. -/
theorem far_right_value (K β κ f s Q I Cu P Ct Su₁ Sp St e εu εp εt A C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub s qone) (reciprocal (qsub s qone)) ≐ qone)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hQ : Γ ⊢[PRAAx] canonical Q)
    (hI : Γ ⊢[PRAAx] I ≐ qmul (reciprocal s) (reciprocal (qsub s qone)))
    (bI : Γ ⊢[PRAAx] bounded I A one)
    (bf : Γ ⊢[PRAAx] bounded (reciprocal f) C one)
    (window : Γ ⊢[PRAAx] distanceBounded (qmul f Q) (qmul I (qsub (qadd Cu P) Ct)) e D)
    (hu : Γ ⊢[PRAAx] distanceBounded Cu (qnegative Su₁) εu D)
    (hp : Γ ⊢[PRAAx] distanceBounded P (qsub (reciprocal (qsub s qone)) Sp) εp D)
    (ht : Γ ⊢[PRAAx] distanceBounded Ct (qnegative St) εt D) :
    Γ ⊢[PRAAx] distanceBounded (referenceValue K β κ f (qadd Su₁ Sp) St s)
      (windowSide K β κ f s Q) (C*(e+A*(εu+εp+εt))) D := by
  let u := reciprocal (qsub s qone)
  let N := qadd (qsub St (qadd Su₁ Sp)) u
  have hN : Γ ⊢[PRAAx] distanceBounded (qsub (qadd Cu P) Ct) N (εu+εp+εt) D :=
    distance_congr (.eqRefl _) (numerator_regroup Su₁ Sp St u) (.eqRefl _) (.eqRefl _)
      (distance_difference_same _ _ _ _ _ _ D hD
        (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD hu hp) ht)
  have hfQ : Γ ⊢[PRAAx] distanceBounded (qmul f Q) (qmul I N) (e+A*(εu+εp+εt)) D :=
    distance_triangle_same _ _ _ _ _ _ hD window (distance_mul_left_one hD bI hN)
  have eQ : Γ ⊢[PRAAx] qmul (reciprocal f) (qmul f Q) ≐ Q :=
    qmul_roundtrip (reciprocal f) f Q ((qmul_commutative _ _).eqTrans hf) hQ
  have eT : Γ ⊢[PRAAx] qmul (reciprocal f) (qmul I N) ≐ transformValue f s N :=
    qmul_congr (.eqRefl _) (qmul_congr hI (.eqRefl _))
  have hTQ : Γ ⊢[PRAAx] distanceBounded (transformValue f s N) Q (C*(e+A*(εu+εp+εt))) D :=
    distance_symmetric _ _ _ _ hD
      (distance_congr eQ eT (.eqRefl _) (.eqRefl _) (distance_mul_left_one hD bf hfQ))
  exact distance_congr (reference_value_far K β κ f (qadd Su₁ Sp) St s hs h1).eqSymm (.eqRefl _)
    (show Γ ⊢[PRAAx] zero+C*(e+A*(εu+εp+εt)) ≐ C*(e+A*(εu+εp+εt)) by ipra_ring) (.eqRefl _)
    (distance_difference_same _ _ _ _ _ _ D hD
      (distance_refl_zero (explicitPart K β κ f s) D hD) hTQ)

#print axioms reference_value_far
#print axioms far_right_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightValue
