import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreGerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementEndpointCentre

/-!
# The real sign test at the centre of a germ of the anchored pole-sum model

## The reference argument

`Lib/Analytic/Landau.lean`, lines 217–256 (`IsPolar.landau`): to the right of the abscissa the
transform `F` of the nonnegative density equals `Ψ`; at a real pole `a` the residue of `Ψ` has real
part `≤ 0` (line 248: `−r(a)`, `r(a) ≥ 0`), while `(x − a)·F(x) ≥ 0` for real `x > a` (lines
194–199). The residue of `Ψ` at an untwisted zero `ρ` of multiplicity `n` is `−n/(φ·ρ(1 − ρ))`.

## The finite form

At the last stage the window value `W` (a positive sum) agrees with the germ value `Q(0)` of the
anchored pole-sum model, `Q = truncatedProduct (polarChart … c μ d) (scaled (anchorGerm κ d) lam)`
(`AgreementEndpointCentre.agreement_at_centre`). Here:

* `last_centre_link`: **the hypothesis `link` of `AgreementEndpointCentre.centre_sign_test`.**

      `|Q(centrePoint) − (lam·C − (lam·k)·(Σ_u − Σ_t)(c))| ≤ E/2^p`,

  with `C = regular K (rb − r0) κ f (c − r0)` and `k = factor f (c − r0) = 1/(f·s(1 − s))`,
  `s = c − r0`, from `LastCentreGerm.germ_centre_link` (the value at `ζ = 0` of the truncated
  product is `lam` times the constant coefficient of the chart of the pole sum, which is within
  `A/(e·J^(d+1))` of the pole-sum model at `c`) and `LastCentreModel.scaled_polar_model` (pole-sum
  model = chart model = regular part minus factor times the difference of the root sums), under
  `lu·A·2^p ≤ E·ld·e·J^(d+1)`, `A = polarRadius Ru Rt F M`.
* `last_centre_sign_contradiction`: **the real sign test at the centre.** `centre_sign_test` with
  `link` discharged, the regular part `lam·C`, the factor `lam·k`, and the dominance by
  `RealClusterDominance.cluster_real_dominant`. The budget is

      `(((1 + E) + B)·(ld·kv) + (lu·ku)·Bt)·D + (ll·kl)·(rightCount·Er)·2^p
          < (ll·kl)·G·(2^p·D)`,

  that is, divided by `ld·kv·2^p·D`,

      `(ll/ld)·(kl/kv)·(G − rightCount·Er/D) > (1 + E)/2^p + B/2^p + (lu/ld)·(ku/kv)·Bt/2^p`:

  the anchor value enters through its lower bound `ll/ld` on the left and its upper bound `lu/ld`
  on the right (`B/2^p ≥ (lu/ld)·Bc/2^p` bounds `lam·C`).

Hypotheses of `last_centre_sign_contradiction` (none proved here):
* from the continuation: `agree` (`|W − Q(centrePoint)| ≤ 2^-p`), `window` (`re W ≥ 0`);
* the germ: `1 ≤ e`, `1 ≤ F`, `2 ≤ J`, `c` canonical, `far` (`polarApart`: the centre is at
  distance `≥ e/F` from every root, from `rb` and from `r0`), `bnd` (`polarBounds`), `hE`;
* the anchor value: `1 ≤ ld`, `lam` a nonnegative real, `ll/ld ≤ |lam| ≤ lu/ld`;
* the dictionary: `hq0`, `hκ` (the residue at `s = 0` and the constant are the values `G(0)`,
  `G(1)` of the root-sum form), the weights `hWu`, `hWt`, the separations `e/F` of the roots from
  `r0` and `r0 + 1` and of the centre from `r0 + 1`;
* the explicit part at `s = c − r0`: `|C| ≤ Bc/2^p`, `lu·Bc ≤ B·ld`, `k` a nonnegative real with
  `kl/kv ≤ |k| ≤ ku/kv`, `1 ≤ kv`;
* the twisted sum: `|Σ_t(c)| ≤ Bt/2^p`;
* the geometry: `k < length Ru`, the three conditions on `c − Ru_k`, `rightSeparated`, `1 ≤ D`,
  `1 ≤ Er`;
* the budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreSign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bounded_product)
open GaussianRationalLowerBounds (lower product_lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (sign positive positive_multiply)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open AnchorGermTable (anchorGerm)
open AnchorGermProduct (truncatedProduct)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open RealClusterCone (realPositive inCone realWithin)
open RealClusterDominance (rightCount rightSeparated cluster_real_dominant)
open AgreementEndpointCentre (centre_sign_test)
open LastCentreGerm (germ_centre_link)
open LastCentreModel (scaled_polar_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The germ value at the centre against the model of the sign test**: the hypothesis `link` of
`AgreementEndpointCentre.centre_sign_test`, with the regular part `lam·C(c − r0)` and the factor
`lam·c(c − r0)`. -/
theorem last_centre_link (K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam e F M J lu ld E p : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hld : Γ ⊢[PRAAx] le one ld) (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (lamUpper : Γ ⊢[PRAAx] bounded lam lu ld)
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    (hE : Γ ⊢[PRAAx] le (lu*polarRadius Ru Rt F M*unit p) (E*(ld*(e*pw J (succ d))))) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
        (scaled (anchorGerm κa d) lam) d d d) (qmul (radiusPoint one (num 8)) qzero))
      (qsub (qmul lam (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)))
        (qmul (qmul lam (ReferenceModelAlgebra.factor f (qsub c r0)))
          (qsub (rootSum Ru (length Ru) c) (rootSum Rt (length Rt) c))))
      E (unit p) :=
  distance_radius_mono _ _ (lu*polarRadius Ru Rt F M) (ld*(e*pw J (succ d))) E (unit p)
    (positive_product _ _ hld
      (positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)))
    (unit_positive p) hE
    (distance_congr (.eqRefl _)
      (scaled_polar_model K rb q0 κ f r0 Ru Wu Rt Wt c e F lam he hF hq0 hκ hWu hWt
        far.andE₂.andE₁ farU0 farU1 far.andE₁ farT0 farT1 far.andE₂.andE₂.andE₂ far1)
      (.eqRefl _) (.eqRefl _)
      (germ_centre_link K rb q0 r0 Ru Wu Rt Wt c μ d κa lam e F M J lu ld he hF hJ hld hc far bnd
        lamUpper))

/-- **The real sign test at the centre of a germ of the anchored pole-sum model.** A window value
`W` with nonnegative real part cannot agree within `2^-p` with the germ value at `ζ = 0` when the
centre `c` is just to the right of a cluster of untwisted roots around `Ru_k` and the budget
holds. -/
theorem last_centre_sign_contradiction (W K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam : PTm n)
    (e F M J lu ld ll E p Bc B Bt ku kl kv G D Er k : PTm n) (φ : Fm PTm n)
    -- the continuation
    (agree : Γ ⊢[PRAAx] distanceBounded W
      (evaluate (truncatedProduct (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
        (scaled (anchorGerm κa d) lam) d d d) (qmul (radiusPoint one (num 8)) qzero))
      one (unit p))
    (window : Γ ⊢[PRAAx] sign (fstT W))
    -- the germ
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hc : Γ ⊢[PRAAx] canonical c)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hE : Γ ⊢[PRAAx] le (lu*polarRadius Ru Rt F M*unit p) (E*(ld*(e*pw J (succ d)))))
    -- the anchor value
    (hld : Γ ⊢[PRAAx] le one ld) (lamPos : Γ ⊢[PRAAx] positive lam)
    (lamUpper : Γ ⊢[PRAAx] bounded lam lu ld) (lamLower : Γ ⊢[PRAAx] lower lam ll ld)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] q0 ≐ logMean f (rootSum Ru (length Ru) r0) (rootSum Rt (length Rt) r0))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f (rootSum Ru (length Ru) (chartOne r0))
      (rootSum Rt (length Rt) (chartOne r0)))
    (hWu : Γ ⊢[PRAAx] weightsFrom Wu Ru (reciprocal f) r0 (length Ru))
    (hWt : Γ ⊢[PRAAx] weightsFrom Wt Rt (qnegative (reciprocal f)) r0 (length Rt))
    (farU0 : Γ ⊢[PRAAx] factorsApart Ru r0 e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart Rt r0 e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub c (chartOne r0)) e F)
    -- the explicit part at `s = c − r0`
    (hkv : Γ ⊢[PRAAx] le one kv)
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)) Bc (unit p))
    (hB : Γ ⊢[PRAAx] le (lu*Bc) (B*ld))
    (weightPos : Γ ⊢[PRAAx] positive (ReferenceModelAlgebra.factor f (qsub c r0)))
    (weightUpper : Γ ⊢[PRAAx] bounded (ReferenceModelAlgebra.factor f (qsub c r0)) ku kv)
    (weightLower : Γ ⊢[PRAAx] lower (ReferenceModelAlgebra.factor f (qsub c r0)) kl kv)
    -- the twisted sum
    (twisted : Γ ⊢[PRAAx] bounded (rootSum Rt (length Rt) c) Bt (unit p))
    -- the geometry
    (hD : Γ ⊢[PRAAx] le one D) (hEr : Γ ⊢[PRAAx] le one Er)
    (hk : Γ ⊢[PRAAx] lt k (length Ru))
    (hpos : Γ ⊢[PRAAx] realPositive (qsub c (entry Ru k)))
    (cone : Γ ⊢[PRAAx] inCone (qsub c (entry Ru k)))
    (close : Γ ⊢[PRAAx] realWithin (qsub c (entry Ru k)) G)
    (sep : Γ ⊢[PRAAx] rightSeparated Ru (length Ru) c k D Er)
    -- the budget
    (budget : Γ ⊢[PRAAx] lt
      ((((one+E) + B) * (ld*kv) + (lu*ku) * Bt) * D +
        (ll*kl) * (rightCount Ru (length Ru) c * Er) * unit p)
      ((ll*kl) * G * (unit p * D))) :
    Γ ⊢[PRAAx] φ :=
  centre_sign_test W _ (rootSum Ru (length Ru) c) (rootSum Rt (length Rt) c)
    (qmul lam (ReferenceModelAlgebra.regular K (qsub rb r0) κ f (qsub c r0)))
    (qmul lam (ReferenceModelAlgebra.factor f (qsub c r0)))
    E p B Bt (lu*ku) (ll*kl) (ld*kv) G (rightCount Ru (length Ru) c * Er) D φ agree window
    (last_centre_link K rb q0 κ f r0 Ru Wu Rt Wt c μ d κa lam e F M J lu ld E p he hF hJ hld hc far
      bnd lamUpper hq0 hκ hWu hWt farU0 farU1 farT0 farT1 far1 hE)
    (positive_product ld kv hld hkv)
    (bounded_radius_mono _ (lu*Bc) (ld*unit p) B (unit p)
      (positive_product _ _ hld (unit_positive p)) (unit_positive p)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (unit p) hB))
      (bounded_product lam _ lu ld Bc (unit p) hld (unit_positive p) lamUpper explicitPart))
    (positive_multiply lam _ lamPos weightPos)
    (bounded_product lam _ lu ld ku kv hld hkv lamUpper weightUpper)
    (product_lower lam _ ll ld kl kv hld hkv lamLower weightLower)
    twisted
    (cluster_real_dominant Ru (length Ru) c k G D Er hD hEr hk hpos cone close sep)
    budget

#print axioms last_centre_link
#print axioms last_centre_sign_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreSign
