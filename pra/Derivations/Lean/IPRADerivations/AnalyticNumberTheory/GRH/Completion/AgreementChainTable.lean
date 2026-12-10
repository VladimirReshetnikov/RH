import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainExit

/-!
# The agreement chain for a window given by one polynomial table

`AgreementChain.agreement_chain` leaves the window side (`sideInputs W Dg Aw D T P x`: lengths,
caps on `|ζ| ≤ 3/4` and changes of centre of the window charts) as a hypothesis. Here it is proved
for the family of charts of ONE polynomial table `Pt` of length `N + 1`
(`ChartDictionaryAffine.chartTable`):

  `W(t,p,x) = chartTable Pt(x) N(x) (c(t,x)) (m(x))`,   `W(t,p,x)(ζ) = Pt(c(t,x) + m·ζ)`

(`tableProgram`, `table_program_at`), with the degree program `onDatum N`. The re-expansion of a
polynomial is exact, so the changes of centre hold at every error
(`ChartDictionaryAffine.chart_overlap_self`), and the caps are caps of `Pt` about the centres
(`chart_disk_cap`).

* `tableStageBody`, `tableInputs`: at every stage `t < T`, the step `c(t,x) + m/2 ≐ c(t+1,x)` and
  a cap `|Pt(c(t,x) + w)| ≤ Aw(t,k_t,x)` on `|w| ≤ R/S` (`centreCap`), with
  `(U/V)·(3/4) ≤ R/S`, `|m| ≤ U/V`;
* `table_side_of_path`: `sideInputs (tableProgram Pt N m c) (onDatum N) Aw D T P x`;
* `table_agreement_chain`: the chain: from `tableInputs`, the path of the model, the clocks and the
  agreement `2^-k_0` on the inner disk of the first chart, the coefficient table of the chart of
  `Pt` against the model chart at the last centre, at precision `P`;
* `table_point`: with the data of the last centre, `|Pt(z) − weightedSum(z)| ≤ 2^-(k+1)` at
  `z = c + m·ζ`, `ζ = u·(4+v)/8`, `|u|, |v| ≤ 1`;
* `window_table_point`: for `Pt = WeightedContourNode.windowTable Pw d f r0` (the weighted window
  `Pw·weightTable` of the contour test, `N = d + 2`) and `|weightTable(z)| ≥ 1/B`:

      `|chartModel K rb κ f r0 Ru Rt z − Pw(z)| ≤ B/2^(k+1)`,

  the formula of `WeightedContourSides.chartAgreeH`/`chartAgreeV` at the point `z`;
* `table_identity_point`: the chain and `table_point` together: a polynomial table that agrees
  with the rational model on the inner disk of the first chart agrees with it at the points
  `c(T,x) + m·ζ`.

The degree `N` is the same at every stage and is also the degree of the model charts, so the path
hypotheses ask `A·2^(k_{t+1}+3) ≤ e·2^(N+1)` at every stage: the table must be given with length
above the largest demand (a table of smaller degree padded by zero coefficients).

Not proved here (named hypotheses): the caps of `Pt` about the centres, the step equations, the
path of the model, the clocks, the starting agreement, and at the last centre the separations, the
caps, the clock `final`, the precision `prec` and (in `window_table_point`) the lower bound of the
weight. A window that is not one polynomial table (the Laplace window with its truncation) is not
covered: its changes of centre carry a truncation tail (`WideCapOverlap`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainTable

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate positive_product qadd qmul)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded)
open GaussianRationalReciprocal (reciprocal qone)
open FinitePolePilotDisk (innerAgreement)
open ChartDictionaryAffine (chartTable subst_chartTable chart_length chart_evaluation chart_disk_cap
  chart_overlap_self centreCap)
open WeightedContourTables (chartOne weightTable polyTable)
open WeightedContourNode (residue chartModel windowTable window_table_length window_table_evaluation)
open ModelGermWeighted (weightedSum)
open ModelGermChart (modelChart)
open WideTransformPair (pairRows stepDemand)
open WideTransformCharts (onDatum on_datum)
open AgreementChainModel (chartSide onStage on_stage centreApart modelRadius modelCap four_positive)
open AgreementChain (sideInputs clockInputs pathInputs agreement_chain)
open AgreementChainExit (chainPoint agreement_at_point agreement_unweighted_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The charts of one table -/

/-- The charts of the table `Pt` (degree `N`, both programs of the datum) along the path `c`, in
the variables `(stage, demand, datum)`. -/
def tableProgram (Pt N m : PTm 1) (c : PTm 2) : PTm 3 :=
  chartTable (onDatum Pt) (onDatum N) (onStage c) (onDatum m)

theorem table_program_at (Pt N m : PTm 1) (c : PTm 2) (t p x : PTm n) :
    inst3 (tableProgram Pt N m c) t p x =
      chartTable (inst1 Pt x) (inst1 N x) (inst2 c t x) (inst1 m x) := by
  have e1 : ∀ g : PTm 1, Syn.subst ![t,p,x] (onDatum g) = inst1 g x := fun g => on_datum g t p x
  have e2 : Syn.subst ![t,p,x] (onStage c) = inst2 c t x := on_stage c t p x
  simp only [tableProgram, inst3, subst_chartTable, e1, e2]

/-- The hypotheses on the table at the stage `t`: the step and the cap about the centre. -/
def tableStageBody (Pt m : PTm 1) (c : PTm 2) (Aw : PTm 3) (D : PR 3) (R S t k x : PTm n) :
    Fm PTm n :=
  (qadd (inst2 c t x) (qmul (inst1 m x) LogDerivGermOverlap.half) ≐ inst2 c (succ t) x) ⋏
  centreCap (inst1 Pt x) (inst2 c t x) R S (inst3 Aw t (ap3 D t k x) x) one

/-- **The window side of one stage for one table.** -/
theorem table_side_stage (Pt N m : PTm 1) (c : PTm 2) (Aw : PTm 3) (D : PR 3)
    (R S U V t k x : PTm n)
    (hP : Γ ⊢[PRAAx] length (inst1 Pt x) ≐ succ (inst1 N x))
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*S) (R*(V*num 4)))
    (body : Γ ⊢[PRAAx] tableStageBody Pt m c Aw D R S t k x) :
    Γ ⊢[PRAAx] chartSide (tableProgram Pt N m c) (onDatum N) Aw D t k x := by
  have h16 : Γ ⊢[PRAAx] le one (V*num 16) := positive_product _ _ hV (by ipra_pos)
  unfold chartSide
  rw [table_program_at, table_program_at, on_datum, on_datum]
  exact .andI (chart_length _ _ _ _) (.andI (chart_length _ _ _ _)
    (.andI
      (chart_disk_cap _ _ _ _ R S _ one U V (num 3) (num 4) hP hS hV four_positive hm reach
        body.andE₂)
      (chart_overlap_self _ _ _ _ _ U V (U*num 10) (V*num 16) (k+two) hP body.andE₁ h16 hV hm
        (le_refl _))))

/-- The hypotheses on the table at every stage `t < T` of the backward schedule. -/
def tableInputs (Pt m : PTm 1) (c : PTm 2) (Aw : PTm 3) (D : PR 3) (R S T P x : PTm n) :
    Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    tableStageBody Pt m c Aw D (Syn.shift R) (Syn.shift S) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The window side of the chain for one table.** -/
theorem table_side_of_path (Pt N m : PTm 1) (c : PTm 2) (Aw : PTm 3) (D : PR 3)
    (R S U V T P x : PTm n)
    (hP : Γ ⊢[PRAAx] length (inst1 Pt x) ≐ succ (inst1 N x))
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*S) (R*(V*num 4)))
    (table : Γ ⊢[PRAAx] tableInputs Pt m c Aw D R S T P x) :
    Γ ⊢[PRAAx] sideInputs (tableProgram Pt N m c) (onDatum N) Aw D T P x := by
  unfold sideInputs
  ipra_enter [hlt] with [hP, hS, hV, hm, reach] using [subst_length, subst_bounded, subst_inst1,
    PTm.subst_num]
  exact table_side_stage Pt N m c Aw D (Syn.shift R) (Syn.shift S) (Syn.shift U) (Syn.shift V)
    (var 0) _ (Syn.shift x) hP hS hV hm reach (table.allOpen.wk.impE hlt)

/-! ### The chain -/

/-- **The agreement chain for one polynomial table.** -/
theorem table_agreement_chain (Pt N K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Aw Aq : PTm 3)
    (D : PR 3) (T P x e F M L U V R S : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hP : Γ ⊢[PRAAx] length (inst1 Pt x) ≐ succ (inst1 N x))
    (hS : Γ ⊢[PRAAx] le one S) (reachT : Γ ⊢[PRAAx] le (U*num 3*S) (R*(V*num 4)))
    (table : Γ ⊢[PRAAx] tableInputs Pt m c Aw D R S T P x)
    (path : Γ ⊢[PRAAx] pathInputs K rb κ f r0 Ru Rt m c (onDatum N) Aq D e F M L T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs (onDatum N) Aw Aq D T P x)
    (start : Γ ⊢[PRAAx] innerAgreement
      (chartTable (inst1 Pt x) (inst1 N x) (inst2 c zero x) (inst1 m x))
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c zero x) (inst1 m x) (inst1 N x)) (horizon D T P zero x)) :
    Γ ⊢[PRAAx] pairRows (chartTable (inst1 Pt x) (inst1 N x) (inst2 c T x) (inst1 m x))
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c T x) (inst1 m x) (inst1 N x)) (inst1 N x) P := by
  have h := agreement_chain (tableProgram Pt N m c) K rb κ f r0 Ru Rt m c (onDatum N) Aw Aq D T P x
    e F M L U V he hF hV hres hm reach
    (table_side_of_path Pt N m c Aw D R S U V T P x hP hS hV hm reachT table) path clocks
    (by rw [table_program_at, on_datum]; exact chart_length _ _ _ _)
    (by rw [table_program_at, on_datum]; exact start)
  rw [table_program_at, on_datum] at h
  exact h

/-! ### The table against the model at a point -/

/-- **A polynomial table against the rational model at a point of the last chart**:
`|Pt(z) − weightedSum(z)| ≤ 2^-(k+1)` at `z = c + m·ζ`, `ζ = u·(4+v)/8`. -/
theorem table_point (Pt N K rb κ f r0 Ru Rt c m p e F M L U V R S Aw Aq k u v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one N)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq)
    (hP : Γ ⊢[PRAAx] length Pt ≐ succ N) (hS : Γ ⊢[PRAAx] le one S)
    (reachT : Γ ⊢[PRAAx] le (U*num 3*S) (R*(V*num 4)))
    (capT : Γ ⊢[PRAAx] centreCap Pt c R S Aw one)
    (final : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) N k) p)
    (prec : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (e*unit (succ N)))
    (obs : Γ ⊢[PRAAx] pairRows (chartTable Pt N c m) (modelChart K rb κ f r0 Ru Rt c m N) N p)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate Pt (qadd c (qmul m (chainPoint u v))))
      (weightedSum K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v)))) one (unit (succ k)) :=
  distance_congr (chart_evaluation Pt N c m (chainPoint u v) hP) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (agreement_at_point (chartTable Pt N c m) K rb κ f r0 Ru Rt c m N p e F M L U V Aw Aq k u v he hF
      hd hV far hres capP hm reach hA (chart_length _ _ _ _)
      (chart_disk_cap Pt N c m R S Aw one U V (num 3) (num 4) hP hS hV four_positive hm reachT capT)
      final prec obs hu hv)

/-- **The window of the contour test against the reference model at a point of the last chart.**
For the weighted window table `windowTable Pw d f r0 = Pw·weightTable` (degree `d + 2`):
`|chartModel(z) − Pw(z)| ≤ B/2^(k+1)` at `z = c + m·ζ`, `ζ = u·(4+v)/8`, if `|weightTable(z)| ≥ 1/B`. -/
theorem window_table_point (Pw d K rb κ f r0 Ru Rt c m p e F M L U V R S Aw Aq k u v B : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq)
    (hPw : Γ ⊢[PRAAx] length Pw ≐ succ d) (hS : Γ ⊢[PRAAx] le one S)
    (reachT : Γ ⊢[PRAAx] le (U*num 3*S) (R*(V*num 4)))
    (capT : Γ ⊢[PRAAx] centreCap (windowTable Pw d f r0) c R S Aw one)
    (final : Γ ⊢[PRAAx] le (stepDemand (Aw+Aq) (d+(one+one)) k) p)
    (prec : Γ ⊢[PRAAx] le (modelRadius Ru Rt F M*unit (k+two)) (e*unit (succ (d+(one+one)))))
    (obs : Γ ⊢[PRAAx] pairRows (chartTable (windowTable Pw d f r0) (d+(one+one)) c m)
      (modelChart K rb κ f r0 Ru Rt c m (d+(one+one))) (d+(one+one)) p)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (far0 : Γ ⊢[PRAAx] lower (qsub c r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (hB : Γ ⊢[PRAAx] le one B)
    (low : Γ ⊢[PRAAx] lower (evaluate (weightTable f r0) (qadd c (qmul m (chainPoint u v)))) one B) :
    Γ ⊢[PRAAx] distanceBounded (chartModel K rb κ f r0 Ru Rt (qadd c (qmul m (chainPoint u v))))
      (evaluate Pw (qadd c (qmul m (chainPoint u v)))) ((one+zero)*B) (unit (succ k)) := by
  have hT := window_table_length (Γ := Γ) Pw d f r0
  have hd : Γ ⊢[PRAAx] le one (d+(one+one)) := le_of_eq_add (d := d+one) (by ipra_ring)
  have value : Γ ⊢[PRAAx]
      evaluate (chartTable (windowTable Pw d f r0) (d+(one+one)) c m) (chainPoint u v) ≐
        qmul (evaluate (weightTable f r0) (qadd c (qmul m (chainPoint u v))))
          (evaluate Pw (qadd c (qmul m (chainPoint u v)))) :=
    (chart_evaluation _ _ c m (chainPoint u v) hT).eqTrans
      ((window_table_evaluation Pw d f r0 _ hPw).eqTrans
        (GaussianRationalPowerAlgebra.qmul_commutative _ _))
  exact agreement_unweighted_point (chartTable (windowTable Pw d f r0) (d+(one+one)) c m) K rb κ f r0
    Ru Rt c m (d+(one+one)) p e F M L U V Aw Aq k u v _ zero B he hF hd hV far hres capP hm reach hA
    (chart_length _ _ _ _)
    (chart_disk_cap _ _ c m R S Aw one U V (num 3) (num 4) hT hS hV four_positive hm reachT capT)
    final prec obs hu hv hf far0 far1 hB low
    (distance_congr value.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (GaussianRationalPowerDifference.distance_refl_zero _ _ (unit_positive _)))

/-! ### The chain and the exit together -/

/-- **The finite identity theorem for a polynomial table.** If the chart of `Pt` at the first
centre agrees with the model chart within `2^-k_0` on the inner disk (`k_0 = horizon D T P 0 x`),
then `|Pt(z) − weightedSum(z)| ≤ 2^-(k+1)` at `z = c(T,x) + m·ζ`, `ζ = u·(4+v)/8`. -/
theorem table_identity_point (Pt N K rb κ f r0 Ru Rt m : PTm 1) (c : PTm 2) (Aw Aq : PTm 3)
    (D : PR 3) (T P x e F M L U V R S k u v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (hP : Γ ⊢[PRAAx] length (inst1 Pt x) ≐ succ (inst1 N x))
    (hS : Γ ⊢[PRAAx] le one S) (reachT : Γ ⊢[PRAAx] le (U*num 3*S) (R*(V*num 4)))
    (table : Γ ⊢[PRAAx] tableInputs Pt m c Aw D R S T P x)
    (path : Γ ⊢[PRAAx] pathInputs K rb κ f r0 Ru Rt m c (onDatum N) Aq D e F M L T P x)
    (clocks : Γ ⊢[PRAAx] clockInputs (onDatum N) Aw Aq D T P x)
    (start : Γ ⊢[PRAAx] innerAgreement
      (chartTable (inst1 Pt x) (inst1 N x) (inst2 c zero x) (inst1 m x))
      (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (inst2 c zero x) (inst1 m x) (inst1 N x)) (horizon D T P zero x))
    (hd : Γ ⊢[PRAAx] le one (inst1 N x))
    (farT : Γ ⊢[PRAAx] centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 c T x) e F)
    (capPT : Γ ⊢[PRAAx] centreCap
      (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x)) (inst2 c T x) e
      (two*F) L one)
    (hAT : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) (inst3 Aq T P x))
    (capT : Γ ⊢[PRAAx] centreCap (inst1 Pt x) (inst2 c T x) R S (inst3 Aw T P x) one)
    (final : Γ ⊢[PRAAx] le (stepDemand (inst3 Aw T P x+inst3 Aq T P x) (inst1 N x) k) P)
    (prec : Γ ⊢[PRAAx] le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (k+two))
      (e*unit (succ (inst1 N x))))
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (inst1 Pt x) (qadd (inst2 c T x) (qmul (inst1 m x) (chainPoint u v))))
      (weightedSum (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x)
        (inst1 Rt x) (qadd (inst2 c T x) (qmul (inst1 m x) (chainPoint u v)))) one (unit (succ k)) :=
  table_point _ _ _ _ _ _ _ _ _ _ _ P e F M L U V R S _ _ k u v he hF hd hV farT hres capPT hm reach
    hAT hP hS reachT capT final prec
    (table_agreement_chain Pt N K rb κ f r0 Ru Rt m c Aw Aq D T P x e F M L U V R S he hF hV hres hm
      reach hP hS reachT table path clocks start) hu hv

#print axioms table_side_of_path
#print axioms table_agreement_chain
#print axioms window_table_point
#print axioms table_identity_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AgreementChainTable
