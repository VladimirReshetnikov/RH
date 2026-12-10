import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourNode
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialReference
import IPRADerivations.Foundations.PowerTactics

/-!
# The far-right identity at one point: the rational model against the window side

## Reference

`New/Reduction/Zeros/PrimeError.lean`: lines 56–58 (`logDerivMean`,
`G_q = (Σ_ψ (logDeriv E_{ψχ_K} − logDeriv E_ψ) − 1)/φ(q)`, `E_χ` the entire function `L(s,χ)`, times
`s − 1` for the principal `χ`); lines 322–351 (`LSeries_lambdaKResidueClass_eq_add_logDerivMean`: for
`Re s > 1`, `Σ λ(n) n^{-s} = s/(φ(s − 1)) + G_q(s)`: orthogonality, and only `ψ = 1` contributes
`1/(s − 1)` because no twist is principal); lines 353–393 (`integral_primeRemainder`: the transform of
`R_q(e^v)` is `(G_q(s)/s − c_q)/(s − 1)`, `c_q = re G_q(1)`). `Lib/Analytic/Landau.lean`, line 229
(`Ψ(s) = K/(s − β) − Φ(s)`) and line 230 (`far_right`: `Ψ = F` for `Re s > β + 2`, `F` the transform
of the positive measure). Everything is an exact identity for `Re s > 1`.

## The chain at one point

The point is `s = a/b + i(j − bH)/b` with `2b ≤ a ≤ 3b`. Its coordinate in the Taylor chart of level
`J` is the vertex `z = centeredVertex J b H a j = s − anchor J`; the root lists of the splits are in
this coordinate. The model `WeightedContourNode.chartModel K rb κ f r0 Ru Rt z` reads the root sums
at `z` and everything else at `s = chartPoint r0 z = z − r0`, so `r0` is the coordinate of `s = 0`
(`r0 = −anchor J`; `r0 + 1` is `PrincipalPoleContourGuards.pole J`).

1. **Window ↔ logarithmic derivatives of the tables** (the Mellin identity and the comparison of
   the Dirichlet names with the tables are already joined for `a ≤ 3b`):
   `DecayGridConcrete.mellin_against_twisted_concrete`,

       `|(count q + 1)·Q_d − I·((Cu + P) − Ct)| ≤ 2^-m`,

   `Q_d` the Mellin prime quadrature of the twisted source on `decayGrid q d a b j H m`
   (`FarRightLinks.mellinQuadrature`), `I = atomFactor … = 1/(s(s − 1))`,
   `Cu = characterSum q J k' z = Σ_{o<count q} −C_o'/C_o(z)`,
   `Ct = twistedCharacterSum q d J k' z = Σ_{o≤count q} −C_{e_o}'/C_{e_o}(z)`,
   `P = principalName q a b j H r₀` (the Dirichlet name of `−L'/L(s,χ₀)`), at the Taylor stage
   `k' = twistStage r q d J b`. Hypotheses: `1 ≤ q`, `d` an odd prime prime to `q`, `1 ≤ b < a ≤ 3b`,
   `j ≤ 2bH`, `H ≤ J + 8`. (For `a > 3b` only the name form `WideRightConcrete.mellin_against_twisted_wide`
   exists; the names are compared with the tables only for `a ≤ 3b`,
   `StageOneOverlapLogDerivative.logarithmic_derivative_against_progression`. On `2 ≤ Re s ≤ 3` this
   is not needed.)
   *Glue*: the table of `logDerivative q o J (k+1) z` is literally the table
   `ownTable q o J k = source … J (k+1)` that the split of stage `k` factors
   (`FarRightSums.table_log_derivative`); so the stage of the identity must be a successor,
   `k' = k + 1` (`FarRightLinks.window_link`).
2. **Logarithmic derivative of a table ↔ root sum of its split**:
   `TubeMarksRightStrip.right_strip_log_derivative`, for a nonprincipal ordinal of any level (here
   `q` and `q·d`), `2b ≤ a ≤ 4b`, `k ≥ 550`:
   `|C_o'(z)/C_o(z) − Σ_i 1/(z − R_{o,i})| ≤ (8 + M·128)/2^(k+1)`, with the success tag of the split,
   `|z| ≤ anchor J` and a slope `|C_o'(z)| ≤ M`. At the vertices both are available: the disk from
   `RetainedTaylorSplitQuotientError.report_anchor_disk` and the slope uniformly in the ordinal,
   `M = derivativeCap q J`; the split succeeds at every stage `k ≥ 550`
   (`RetainedHorizontalNonprincipalCenter.split_success`). So at a vertex this link has no
   hypothesis beyond the position of the vertex and `550 ≤ k` (`FarRightLinks.table_link`).
   *Glue*: the sum over the ordinals of the root sums is the root sum of the concatenated list
   (`FarRightConcat.root_sum_fold`, `FarRightSums.character_sum_against_roots`,
   `twisted_sum_against_roots`): `Cu ≈ −Σ(untwistedRoots q J k)`, `Ct ≈ −Σ(twistedRoots q d J k)`.
3. **The principal character**: `P ≈ 1/(s − 1) − Σ_{r ∈ Rp} 1/(z − r)`, `Rp` the root list of the
   split of the principal table (the table of `(s − 1)·L(s,χ₀)`). No existing theorem proves this on
   `2 ≤ Re s ≤ 3`; it is the hypothesis `principal`. The half "principal table ↔ root sum" exists
   there (`PrincipalRightContourRootSum.principal_row_at_right`, exact for the returned split at the
   stage `reportSplitStage q J L`, and `PrincipalRightUniformSplitTransfer.right_strip_split_transfer`
   for the source table); the half "principal name ↔ principal table" exists only in a disk about
   `1` (`PrimeWindowTowerPrincipalColumn.principal_column_at_vertex`, `PrincipalPoleGlue`).
4. **Root sums and explicit terms = model**: `FarRightValue.reference_value_far` (from
   `ReferenceModelAlgebra.corrected_transform`): with `Su`, `St` the root sums of the untwisted and
   of the twisted list,

       `Ψ(s) = K/(s − β) + 1/(f(s − 1)²) + κ/(s − 1) − (1/f)·(1/(s(s − 1)))·((St − Su) + 1/(s − 1))`,

   and `(St − Su) + 1/(s − 1)` is what the links 1–3 give for `(Cu + P) − Ct`: the principal name
   brings the `1/(s − 1)` (the term `s/(φ(s − 1))` of the reference together with the `−1` of `G_q`)
   and its root list `Rp` joins the untwisted list.

So the model must be built from the lists `Ru = append (untwistedRoots q J k) Rp` (all characters
modulo `q`: the `count q` nonprincipal tables and the principal table) and `Rt = twistedRoots q d J k`
(the `count q + 1` twists at level `q·d`), and the window side forces exactly one constant:
`f = count q + 1`, the factor of `Q_d` in link 1 (the number of characters). The constants `K`,
`β = rb − r0` and `κ` are NOT constrained by the far-right identity: they enter the model and the
window side through the same term `FarRightValue.explicitPart`, the transform of the explicit part
`K·e^{(β−1)v} + v/φ + κ` of the density. Their finite counterparts are in the window density
`(1/b)·(Bar/D − R(y))` of `WindowBridgeNode`: by `WindowBridgeSum.window_mellin_bridge`,
`Q_d = (barrier quadrature) + (log quadrature) − (window quadrature) − (centre quadrature)`, so

    `windowSide = (window quadrature) + [K/(s − β) − barrier] + [1/(f(s − 1)²) − log] + [κ/(s − 1) + centre]`;

`K/(s − β)` is the transform of the barrier `Bar/D ≈ 2·y^{-j/w}` (`K = 2`, `β = 1 − j/w`), `κ` is the
centre `(c₊ − c₋)/F` (the node centre `c_i/F_i` of `NodeDensityFixed`), the counterpart of
`re G_q(1)`. The three brackets are not estimated anywhere (`WindowBridgeSum`, module doc).

## Results

* `far_right_point` (arbitrary terms, arbitrary context, any point `z`): the links 1–3 as
  hypotheses in the forms above, and the chart facts at the point, give

      `|chartModel K rb κ f r0 (append (untwistedRoots q J k) Rp) (twistedRoots q d J k) z
          − windowSide K (rb − r0) κ f s Q|
        ≤ C·(e + A·(count q·εu + εp + (count q + 1)·εt))/D`,

  `e/D` the error of link 1, `εu/D`, `εt/D` those of link 2 at the levels `q`, `q·d`, `εp/D` that of
  link 3, `|I| ≤ A`, `|1/f| ≤ C`.
* `far_right_point_scheduled` (programs of one variable): the links 1 and 2 discharged by
  `FarRightLinks.window_link`, `table_link`, `atom_bound`, `natural_inverse`,
  `natural_reciprocal_bound` at the vertex of the point, with `f = count q + 1`,
  `Q = mellinQuadrature q d a b j H m`, `D = 2^m`, `e = 1`, `A = b⁴`, `C = 1`,
  `εu = 8 + 128·derivativeCap q J`, `εt = 8 + 128·derivativeCap (q·d) J`.

* `far_right_point_concrete`: the same with the stage of the splits fixed by link 1,
  `k = tableStage r q d J b` (`k + 1 = twistStage r q d J b ≥ 551`, `r = decayPrecision q d a b j H m`).

Not proved here (named hypotheses of `far_right_point_concrete`):

* the point, level and twist conditions `hq hd ho hc hb hleft h3 hj hH`;
* `hm`: `m ≤ twistStage r q d J b` (the errors `2^-(k+1)` of link 2 are stated at `2^-m`);
* `principal`: link 3 (open);
* the chart facts at the point: `hs`, `h1` (`s ≠ 0`, `s ≠ 1` as reciprocal identities for
  `s = chartPoint r0 z`), `hI` (`atomFactor … ≐ (1/s)·(1/(s − 1))`: the Mellin point of link 1 and
  the chart point of the model are the same point).

The grid, the quadrature `Q` and the stage `k` depend on the point (through `a`, `b`, `j`); nothing
is proved here about a disk of points with one grid and one stage, about a polynomial table of the
window side, or about the window quadrature itself (the three brackets above).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (dyadic_weaken)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersSum (characterSum)
open MellinTwistModel (twistedCharacterSum)
open MellinTwistPrincipal (principalName)
open MellinBridgePower (mellinPoint atomFactor)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TwistScheduleSmall (twistStage)
open DecayGridConcrete (decayPrecision)
open ReferenceModelAlgebra (referenceValue subst_referenceValue)
open WeightedContourTables (chartPoint chartPole)
open WeightedContourNode (chartModel)
open SplitLogDerivModel (logValue)
open FarRightConcat (root_sum_append)
open FarRightValue (windowSide far_right_value)
open FarRightSums (ownTable ownRoots untwistedRoots twistedRoots character_sum_against_roots
  twisted_sum_against_roots)
open FarRightLinks (table_link atom_bound natural_inverse natural_reciprocal_bound mellinQuadrature
  mellin_quadrature_canonical window_link tableStage table_stage_succ table_stage_large)

section Point

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem untwisted_congr {K β κ f Su Su' St s : PTm n} (h : Γ ⊢[PRAAx] Su ≐ Su') :
    Γ ⊢[PRAAx] referenceValue K β κ f Su St s ≐ referenceValue K β κ f Su' St s := by
  ipra_congr (referenceValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl K, .eqRefl β, .eqRefl κ, .eqRefl f, h, .eqRefl St, .eqRefl s]
    using [subst_referenceValue]

/-- **The far-right identity at one point.** The rational model built from the concatenated root
lists of all tables is within `C·(e + A·(count q·εu + εp + (count q + 1)·εt))/D` of the window side
`explicitPart − Q`, from the window identity on the tables (`window`), the root sums of the tables
(`untwisted`, `twisted`: at every ordinal) and the principal link (`principal`). -/
theorem far_right_point (q d J k z r0 K rb κ f Q I P Rp e εu εp εt A C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] qmul (chartPoint r0 z) (reciprocal (chartPoint r0 z)) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub (chartPoint r0 z) qone)
      (reciprocal (qsub (chartPoint r0 z) qone)) ≐ qone)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hQ : Γ ⊢[PRAAx] canonical Q)
    (hI : Γ ⊢[PRAAx] I ≐
      qmul (reciprocal (chartPoint r0 z)) (reciprocal (qsub (chartPoint r0 z) qone)))
    (bI : Γ ⊢[PRAAx] bounded I A one)
    (bf : Γ ⊢[PRAAx] bounded (reciprocal f) C one)
    (window : Γ ⊢[PRAAx] distanceBounded (qmul f Q)
      (qmul I (qsub (qadd (characterSum q J (succ k) z) P) (twistedCharacterSum q d J (succ k) z)))
      e D)
    (untwisted : ∀ o : PTm n, (lt o (count q) :: Γ) ⊢[PRAAx] distanceBounded
      (logValue (ownTable q o J k) z)
      (rootSum (ownRoots q o J k) (length (ownRoots q o J k)) z) εu D)
    (twisted : ∀ o : PTm n, (lt o (succ (count q)) :: Γ) ⊢[PRAAx] distanceBounded
      (logValue (ownTable (q*d) (entry (table q d) o) J k) z)
      (rootSum (ownRoots (q*d) (entry (table q d) o) J k)
        (length (ownRoots (q*d) (entry (table q d) o) J k)) z) εt D)
    (principal : Γ ⊢[PRAAx] distanceBounded P
      (qsub (reciprocal (qsub (chartPoint r0 z) qone)) (rootSum Rp (length Rp) z)) εp D) :
    Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ f r0 (append (untwistedRoots q J k) Rp) (twistedRoots q d J k) z)
      (windowSide K (chartPole r0 rb) κ f (chartPoint r0 z) Q)
      (C*(e+A*(count q*εu+εp+succ (count q)*εt))) D :=
  distance_congr (untwisted_congr (root_sum_append (untwistedRoots q J k) Rp z).eqSymm)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (far_right_value K (chartPole r0 rb) κ f (chartPoint r0 z) Q I (characterSum q J (succ k) z) P
      (twistedCharacterSum q d J (succ k) z)
      (rootSum (untwistedRoots q J k) (length (untwistedRoots q J k)) z)
      (rootSum Rp (length Rp) z)
      (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) z)
      e (count q*εu) εp (succ (count q)*εt) A C D hD hs h1 hf hQ hI bI bf window
      (character_sum_against_roots q J k z εu D hD untwisted) principal
      (twisted_sum_against_roots q d J k z εt D hD twisted))

end Point

/-! ### The links 1 and 2 discharged -/

variable {Γ : List (Fm PTm 1)}

/-- **The far-right identity at a vertex of the strip `2 ≤ Re s ≤ 3`, on the concrete grid.** -/
theorem far_right_point_scheduled (q d J a b H j m k r0 K rb κ Rp εp : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hstage : Γ ⊢[PRAAx] twistStage (decayPrecision q d a b j H m) q d J b ≐ succ k)
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hm : Γ ⊢[PRAAx] le m (succ k))
    (hs : Γ ⊢[PRAAx] qmul (chartPoint r0 (centeredVertex J b H a j))
      (reciprocal (chartPoint r0 (centeredVertex J b H a j))) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub (chartPoint r0 (centeredVertex J b H a j)) qone)
      (reciprocal (qsub (chartPoint r0 (centeredVertex J b H a j)) qone)) ≐ qone)
    (hI : Γ ⊢[PRAAx] atomFactor (mellinPoint a b j (b*H) b) (b*b) ≐
      qmul (reciprocal (chartPoint r0 (centeredVertex J b H a j)))
        (reciprocal (qsub (chartPoint r0 (centeredVertex J b H a j)) qone)))
    (principal : Γ ⊢[PRAAx] distanceBounded
      (principalName q a b j H (binaryLength (b*b*(b*b))+succ m))
      (qsub (reciprocal (qsub (chartPoint r0 (centeredVertex J b H a j)) qone))
        (rootSum Rp (length Rp) (centeredVertex J b H a j))) εp (unit m)) :
    Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) r0
        (append (untwistedRoots q J k) Rp) (twistedRoots q d J k) (centeredVertex J b H a j))
      (windowSide K (chartPole r0 rb) κ (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (chartPoint r0 (centeredVertex J b H a j)) (mellinQuadrature q d a b j H m))
      (one*(one+(b*b*(b*b))*(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+εp+
        succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8)))))) (unit m) := by
  have ha : Γ ⊢[PRAAx] lt b a :=
    le_trans (show Γ ⊢[PRAAx] le (succ b) (two*b) by ipra_le! with [hb]) hleft
  have hright : Γ ⊢[PRAAx] le a (num 4*b) :=
    le_trans h3 (le_of_eq_add (d := b) (by ipra_ring))
  have hqd : Γ ⊢[PRAAx] le one (q*d) :=
    positive_product _ _ hq (le_trans Common.one_le_two
      (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  exact far_right_point q d J k (centeredVertex J b H a j) r0 K rb κ
    (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) (mellinQuadrature q d a b j H m)
    (atomFactor (mellinPoint a b j (b*H) b) (b*b))
    (principalName q a b j H (binaryLength (b*b*(b*b))+succ m)) Rp one
    (num 8+derivativeCap q J*(num 8*(two*num 8))) εp
    (num 8+derivativeCap (q*d) J*(num 8*(two*num 8))) (b*b*(b*b)) one (unit m)
    (unit_positive m) hs h1 (natural_inverse (count q))
    (mellin_quadrature_canonical q d a b j H m) hI
    (atom_bound a b j H hb ha) (natural_reciprocal_bound (count q))
    (window_link q d J a b H j m k hq hd ho hc hb ha h3 hj hH hstage)
    (fun o => dyadic_weaken _ _ _ m (succ k) hm.wk
      (table_link q o J k b H a j (Common.pos_of_one_le hq).wk Prf.hyp0 hb.wk hleft.wk hright.wk
        hj.wk hH.wk hk.wk))
    (fun o => dyadic_weaken _ _ _ m (succ k) hm.wk
      (table_link (q*d) (entry (table q d) o) J k b H a j (Common.pos_of_one_le hqd).wk
        (twist_table_live q d o hq.wk hd.wk ho.wk hc.wk Prf.hyp0).andE₁ hb.wk hleft.wk hright.wk
        hj.wk hH.wk hk.wk))
    principal

/-- **The same at the stage fixed by the Mellin identity**: the splits are those of the stage
`k = tableStage r q d J b` (`k + 1 = twistStage r q d J b`, `r = decayPrecision q d a b j H m`). -/
theorem far_right_point_concrete (q d J a b H j m r0 K rb κ Rp εp : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hm : Γ ⊢[PRAAx] le m (twistStage (decayPrecision q d a b j H m) q d J b))
    (hs : Γ ⊢[PRAAx] qmul (chartPoint r0 (centeredVertex J b H a j))
      (reciprocal (chartPoint r0 (centeredVertex J b H a j))) ≐ qone)
    (h1 : Γ ⊢[PRAAx] qmul (qsub (chartPoint r0 (centeredVertex J b H a j)) qone)
      (reciprocal (qsub (chartPoint r0 (centeredVertex J b H a j)) qone)) ≐ qone)
    (hI : Γ ⊢[PRAAx] atomFactor (mellinPoint a b j (b*H) b) (b*b) ≐
      qmul (reciprocal (chartPoint r0 (centeredVertex J b H a j)))
        (reciprocal (qsub (chartPoint r0 (centeredVertex J b H a j)) qone)))
    (principal : Γ ⊢[PRAAx] distanceBounded
      (principalName q a b j H (binaryLength (b*b*(b*b))+succ m))
      (qsub (reciprocal (qsub (chartPoint r0 (centeredVertex J b H a j)) qone))
        (rootSum Rp (length Rp) (centeredVertex J b H a j))) εp (unit m)) :
    Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ (StandardGaussianFiniteFolds.naturalPoint (succ (count q))) r0
        (append (untwistedRoots q J (tableStage (decayPrecision q d a b j H m) q d J b)) Rp)
        (twistedRoots q d J (tableStage (decayPrecision q d a b j H m) q d J b))
        (centeredVertex J b H a j))
      (windowSide K (chartPole r0 rb) κ (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (chartPoint r0 (centeredVertex J b H a j)) (mellinQuadrature q d a b j H m))
      (one*(one+(b*b*(b*b))*(count q*(num 8+derivativeCap q J*(num 8*(two*num 8)))+εp+
        succ (count q)*(num 8+derivativeCap (q*d) J*(num 8*(two*num 8)))))) (unit m) :=
  far_right_point_scheduled q d J a b H j m (tableStage (decayPrecision q d a b j H m) q d J b)
    r0 K rb κ Rp εp hq hd ho hc hb hleft h3 hj hH (table_stage_succ _ q d J b)
    (table_stage_large _ q d J b)
    (le_congr (.eqRefl m) (table_stage_succ _ q d J b) hm) hs h1 hI principal

#print axioms far_right_point
#print axioms far_right_point_scheduled
#print axioms far_right_point_concrete

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPoint
