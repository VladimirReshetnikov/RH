import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChain
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Leaving the last chart of the agreement chain: agreement with the model at a point

`AgreementChain.agreement_chain` ends with the coefficient table of a window chart `W` against the
model chart `Q = modelChart K rb κ f r0 Ru Rt c m d` at the last centre `c`, at a precision `p`:
`WideTransformPair.pairRows W Q d p`. This module reads that table at points. All statements are
for arbitrary terms `W`, `c`, `m`, `d`, `p`.

The chart variable `ζ` sits at `z = c + m·ζ`. For `|u| ≤ 1`, `|v| ≤ 1` the point
`chainPoint u v = u·(4+v)/8` satisfies `|ζ| ≤ 5/8`; with `v = 0` and `u = 2ζ` these points fill the
disk `|ζ| ≤ 1/2`, i.e. `|z − c| ≤ |m|/2`. Write `A = (N_u + N_t + M)·2F` (`modelRadius`).

* `agreement_inner`: `|W(ζ) − Q(ζ)| ≤ 2^-(p ∸ ℓ)` on `|ζ| ≤ 1/8`, `ℓ = binaryLength (d+1)`, if
  `ℓ ≤ p` (no caps needed);
* `agreement_exit`: `|W(ζ) − Q(ζ)| ≤ 2^-(k+2)` at `ζ = chainPoint u v`, from the caps of `W` and
  of the model on `|ζ| ≤ 3/4` and `stepDemand (Aw + Aq) d k ≤ p`;
* `agreement_at_point`: if moreover `A·2^(k+2) ≤ e·2^(d+1)`, then
  `|W(ζ) − weightedSum(z)| ≤ 2^-(k+1)`, `z = c + m·ζ`: the window chart against the rational
  model itself;
* `agreement_weighted_point`: the same against `weightTable(z)·chartModel(z)`, i.e.
  `φ·s(s − 1)·Ψ(s)`, if `f·(1/f) ≐ 1` and `c` is at distance at least `e/F` from `r0` and `r0 + 1`;
* `cancel_weight`: `|Y − ω·Ψ| ≤ 1/D`, `|Y − ω·X| ≤ a/D` and `|ω| ≥ 1/B` give
  `|Ψ − X| ≤ (1 + a)·B/D`;
* `agreement_unweighted_point`: for a value `X` with `|W(ζ) − weightTable(z)·X| ≤ a·2^-(k+1)` and
  `|weightTable(z)| ≥ 1/B`:

      `|chartModel K rb κ f r0 Ru Rt z − X| ≤ (1 + a)·B/2^(k+1)`,

  the shape of `WeightedContourSides.chartAgreeH`/`chartAgreeV` at one node (`X = Pw(z)`).

Not proved here (named hypotheses): the table `obs` (the conclusion of the chain); the length and
the cap of `W`; the separations of the last centre, the residue bound, the cap of the polynomial
part, `|m| ≤ U/V`, `(U/V)·(3/4) ≤ e/(2F)`; the clock `final` and the precision relation `prec`;
in the last statement the lower bound `low` of the weight at `z` and the relation `link` between
the window chart and the window value `X`. Nothing is proved about all nodes of a side of a
rectangle: one exit disk has radius `|m|/2 ≤ δ/3`, so a side needs several chain ends.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainExit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower norm_positive cancel_bounded_product)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalReciprocal (reciprocal qone bound_congr bounded_product)
open GaussianRootSchedule (binaryLength)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open LogDerivGermOverlap (old_point_bound)
open ChartDictionaryAffine (centreCap)
open WeightedContourTables (chartOne weightTable polyTable)
open WeightedContourNode (residue chartModel chart_weighted_model)
open ModelGermPole (unit_succ pole_guard)
open ModelGermOverlap (chart_point_inner)
open ModelGermWeighted (weightedSum)
open ModelGermChart (modelChart model_chart_length model_chart_error)
open WideTransformPair (pairRows stepDemand disk_of_pair_rows rotated_pair_point)
open AgreementChainModel (centreApart modelRadius modelCap model_cap_unit four_positive
  wide_of_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The exit points -/

/-- The point `u·(4+v)/8` of a chart. -/
abbrev chainPoint (u v : PTm n) : PTm n :=
  qmul u (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))

theorem chain_point_bound (u v : PTm n) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hv : Γ ⊢[PRAAx] bounded v one one) : Γ ⊢[PRAAx] bounded (chainPoint u v) (num 3) (num 4) :=
  wide_of_overlap _ (bound_congr (.eqRefl _) (one_mul _) (one_mul _)
    (bounded_product u _ one one (num 10) (num 16) (le_refl one) (by ipra_pos) hu
      (old_point_bound v hv)))

private theorem unit_add_two (k : PTm n) : Γ ⊢[PRAAx] unit (k+two) ≐ two*unit (succ k) :=
  (congrAp2 powF (show Γ ⊢[PRAAx] k+two ≐ succ (succ k) by ipra_ring) (.eqRefl two)).eqTrans
    (unit_succ (succ k))

/-! ### The window chart against the model chart -/

/-- The table at the last centre gives the agreement on the inner disk. -/
theorem agreement_inner (W K rb κ f r0 Ru Rt c m d p : PTm n)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (hp : Γ ⊢[PRAAx] le (binaryLength (succ d)) p)
    (obs : Γ ⊢[PRAAx] pairRows W (modelChart K rb κ f r0 Ru Rt c m d) d p) :
    Γ ⊢[PRAAx] innerAgreement W (modelChart K rb κ f r0 Ru Rt c m d)
      (monus p (binaryLength (succ d))) :=
  disk_of_pair_rows W _ d p hW (model_chart_length _ _ _ _ _ _ _ _ _ _) hp obs

/-- **Exit from the last chart**: `|W(ζ) − Q(ζ)| ≤ 2^-(k+2)` at `ζ = u·(4+v)/8`. -/
theorem agreement_exit (W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one)
    (final : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) d k) p)
    (obs : Γ ⊢[PRAAx] pairRows W (modelChart K rb κ f r0 Ru Rt c m d) d p)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W (chainPoint u v))
      (evaluate (modelChart K rb κ f r0 Ru Rt c m d) (chainPoint u v)) one (unit (k+two)) :=
  rotated_pair_point W _ d Aw Aq p k u v hW (model_chart_length _ _ _ _ _ _ _ _ _ _) capW
    (model_cap_unit K rb κ f r0 Ru Rt c m d e F M L U V Aq he hF hd hV far hres capP hm reach hA)
    final obs hu hv

/-! ### The window chart against the model -/

/-- **Agreement with the rational model at a point of the last chart.** With
`A·2^(k+2) ≤ e·2^(d+1)`: `|W(ζ) − weightedSum(c + m·ζ)| ≤ 2^-(k+1)` at `ζ = u·(4+v)/8`. -/
theorem agreement_at_point (W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one)
    (final : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) d k) p)
    (prec : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (e*unit (succ d)))
    (obs : Γ ⊢[PRAAx] pairRows W (modelChart K rb κ f r0 Ru Rt c m d) d p)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W (chainPoint u v))
      (weightedSum K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v)))) one (unit (succ k)) := by
  have hk := unit_positive (Γ := Γ) (k+two)
  have hden : Γ ⊢[PRAAx] le one (e*unit (succ d)) := positive_product _ _ he (unit_positive _)
  have exit := agreement_exit W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v he hF hd hV far
    hres capP hm reach hA hW capW final obs hu hv
  have err := model_chart_error K rb κ f r0 Ru Rt c m d e F M U V (num 3) (num 4) (chainPoint u v)
    he hF hd hV four_positive far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ hres hm reach
    (chain_point_bound u v hu hv)
  have err1 := distance_radius_mono _ _ _ _ one (unit (k+two)) hden hk
    (le_congr (.eqRefl _) (one_mul _).eqSymm prec) err
  have halves : Γ ⊢[PRAAx] le ((one+one)*unit (succ k)) (one*unit (k+two)) :=
    le_congr (show Γ ⊢[PRAAx] two*unit (succ k) ≐ (one+one)*unit (succ k) by ipra_ring)
      ((one_mul _).eqTrans (unit_add_two k)).eqSymm (le_refl (two*unit (succ k)))
  exact distance_radius_mono _ _ (one+one) (unit (k+two)) one (unit (succ k)) hk (unit_positive _)
    halves
    (distance_triangle_same _ _ _ one one (unit (k+two)) hk exit
      (distance_symmetric _ _ _ _ hk err1))

/-- **Agreement with `φ·s(s − 1)·Ψ(s)` at a point of the last chart.** -/
theorem agreement_weighted_point (W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one)
    (final : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) d k) p)
    (prec : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (e*unit (succ d)))
    (obs : Γ ⊢[PRAAx] pairRows W (modelChart K rb κ f r0 Ru Rt c m d) d p)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F) :
    Γ ⊢[PRAAx] distanceBounded (evaluate W (chainPoint u v))
      (qmul (evaluate (weightTable f r0) (qadd c (qmul m (chainPoint u v))))
        (chartModel K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v))))) one (unit (succ k)) := by
  have h2F : Γ ⊢[PRAAx] le one (two*F) := positive_product two F Common.one_le_two hF
  have hw := chart_point_inner m e F U V (num 3) (num 4) (chainPoint u v) hF hV four_positive hm
    reach (chain_point_bound u v hu hv)
  have split : Γ ⊢[PRAAx]
      qmul (evaluate (weightTable f r0) (qadd c (qmul m (chainPoint u v))))
        (chartModel K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v)))) ≐
        weightedSum K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v))) :=
    chart_weighted_model K rb κ f r0 Ru Rt _ hf
      (norm_positive _ e (two*F) he h2F (pole_guard r0 c e F _ hF far0 hw))
      (norm_positive _ e (two*F) he h2F (pole_guard (chartOne r0) c e F _ hF far1 hw))
      (norm_positive _ e (two*F) he h2F (pole_guard rb c e F _ hF far.andE₂.andE₂ hw))
  exact distance_congr (.eqRefl _) split.eqSymm (.eqRefl _) (.eqRefl _)
    (agreement_at_point W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v he hF hd hV far hres
      capP hm reach hA hW capW final prec obs hu hv)

/-! ### Removing the weight -/

private theorem factor_out (ω Ψ X : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul ω Ψ) (qmul ω X) ≐ qmul (qsub Ψ X) ω := by ipra_gauss_eq

/-- `|Y − ω·Ψ| ≤ 1/D`, `|Y − ω·X| ≤ a/D` and `|ω| ≥ 1/B` give `|Ψ − X| ≤ (1 + a)·B/D`. -/
theorem cancel_weight (Y ω Ψ X a D B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (low : Γ ⊢[PRAAx] lower ω one B)
    (model : Γ ⊢[PRAAx] distanceBounded Y (qmul ω Ψ) one D)
    (link : Γ ⊢[PRAAx] distanceBounded Y (qmul ω X) a D) :
    Γ ⊢[PRAAx] distanceBounded Ψ X ((one+a)*B) D :=
  cancel_bounded_product (qsub Ψ X) ω (one+a) D B (qsub_canonical Ψ X) hD hB low
    (bound_congr (factor_out ω Ψ X) (.eqRefl _) (.eqRefl _)
      (distance_triangle_same _ _ _ one a D hD (distance_symmetric _ _ _ _ hD model) link))

/-- **Agreement of a window value with the reference model `Ψ` at a point of the last chart**, in
the shape of `WeightedContourSides.chartAgreeH` at one node: `|chartModel(z) − X| ≤ (1+a)·B/2^(k+1)`
at `z = c + m·ζ`, `ζ = u·(4+v)/8`. -/
theorem agreement_unweighted_point
    (W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v X a B : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq)
    (hW : Γ ⊢[PRAAx] length W ≐ succ d) (capW : Γ ⊢[PRAAx] diskCap W (num 3) (num 4) Aw one)
    (final : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) d k) p)
    (prec : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (e*unit (succ d)))
    (obs : Γ ⊢[PRAAx] pairRows W (modelChart K rb κ f r0 Ru Rt c m d) d p)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (hB : Γ ⊢[PRAAx] le one B)
    (low : Γ ⊢[PRAAx] lower (evaluate (weightTable f r0) (qadd c (qmul m (chainPoint u v)))) one B)
    (link : Γ ⊢[PRAAx] distanceBounded (evaluate W (chainPoint u v))
      (qmul (evaluate (weightTable f r0) (qadd c (qmul m (chainPoint u v)))) X) a (unit (succ k))) :
    Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v)))) X
      ((one+a)*B) (unit (succ k)) :=
  cancel_weight _ _ _ X a (unit (succ k)) B (unit_positive _) hB low
    (agreement_weighted_point W K rb κ f r0 Ru Rt c m d p e F M L U V Aw Aq k u v he hF hd hV far
      hres capP hm reach hA hW capW final prec obs hu hv hf far0 far1) link

#print axioms agreement_inner
#print axioms agreement_at_point
#print axioms agreement_unweighted_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainExit
