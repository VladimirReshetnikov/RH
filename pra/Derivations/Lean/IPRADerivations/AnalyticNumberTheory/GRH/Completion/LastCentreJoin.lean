import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreSign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LastCentreGeometry

/-!
# The real sign test at the last centre of the stage path of the continuation

`AgreementEndpointCentre.agreement_at_centre` gives, at the last stage `T′ = T(x)` of the
node-source continuation with the germs of the anchored pole-sum model along the path
`ctr = ModelJoinPath.joinCentre g r0`,

  `|W_T(0) − Q_T(0)| ≤ 2^-(P′ ∸ (d+1))`   and   `re W_T(0) ≥ 0`

(`lastWindow`, `anchoredGerm`, `lastPrecision`, at `centrePoint`). Here this conjunction is the
hypothesis `both`, and the real sign test is run at the last centre

  `c = lastCentre g r0 T x = σ_{T′} + r0`,

against the rightmost untwisted root of the box about the height of the path,
`ρ = boxRoot Ru r0 x Ku H S = Ru_k`, `k = boxRightmost Ru Ku r0 H S`:

* `last_centre_sign_join`: **contradiction** from `both`, the geometry of
  `LastCentreGeometry` (the stage `T′` has the gap `e/F` from `ρ`, the stage `T′ + 1` fails it,
  `|im (r0 − ρ)| ≤ h/s ≤ e/F`, `2·G·(e/F + u/(2v′)) ≤ 1`, `D/E ≤ H/S`), and the inputs of
  `LastCentreSign.last_centre_sign_contradiction` at `c`. The three conditions on `c − ρ`, the
  index bound and the separation of the roots to the right of `c` are discharged.

Hypotheses (none proved here): `both`; the guards `1 ≤ w`, `1 ≤ v′`, `1 ≤ e`, `1 ≤ F`, `2 ≤ J`,
`1 ≤ s`, `1 ≤ S`, `1 ≤ D`, `1 ≤ Er`, `1 ≤ ld`, `1 ≤ kv`; `gap`, `next`, `near`, `hhe`, `hG`;
`length Ru = Ku + 1`, `D·S ≤ Er·H`; and the hypotheses of `last_centre_sign_contradiction` on the
germ (`far`, `bnd`, `hE`), the anchor value, the dictionary, the explicit part, the twisted sum
and the budget. `gap` is the hypothesis `gapU` of `BoxRightmostJoin.model_join_contradiction_gaps`
with the same `e`, `F`; `gap` and `next` hold at `T′ = LastCentreStage.lastStage …` by
`LastCentreStage.last_stage_gap`, `last_stage_next`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreJoin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate canonical qadd_canonical)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (sign positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ReferenceModelAlgebra (logMean)
open ModelJoinPath (joinCentre join_centre_at)
open ModelJoinProduct (productProgram product_program_at)
open PoleSumAlgebra (weightsFrom)
open PoleSumChart (polarApart polarBounds polarRadius)
open PoleSumStage (polarProgram polar_program_at)
open PoleSumAnchor (anchorFamily anchor_family_at)
open RealClusterDominance (rightCount)
open BoxRightmostGap (gapAbove sizeWithin)
open BoxRightmostSearch (boxRightmost box_rightmost_bound)
open AgreementEndpointCentre (centrePoint lastWindow anchoredGerm lastPrecision)
open LastCentreGeometry (join_stage_conditions join_right_separated)
open LastCentreSign (last_centre_sign_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The last centre of the stage path: `σ_{T(x)} + r0`. -/
abbrev lastCentre (g : Grid) (r0 T : PTm 1) (x : PTm n) : PTm n :=
  inst2 (joinCentre g r0) (scalarAt T x) x

/-- The rightmost untwisted root of the box about the height of the path. -/
abbrev boxRoot (Ru r0 : PTm 1) (x Ku H S : PTm n) : PTm n :=
  entry (inst1 Ru x) (boxRightmost (inst1 Ru x) Ku (inst1 r0 x) H S)

/-- **The real sign test at the last centre of the stage path.** -/
theorem last_centre_sign_join (g : Grid) (s₀ : Inputs) (cc T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κa : PTm 1) (lam : PTm 3)
    (x κ f e F M J lu ld ll E Bc B Bt ku kl kv G D Er Ku H S h s : PTm n) (φ : Fm PTm n)
    -- the agreement and the sign of the window at the last centre
    (both : Γ ⊢[PRAAx]
      distanceBounded (evaluate (lastWindow g s₀ cc T P x) centrePoint)
        (evaluate (anchoredGerm K rb q0 r0 Ru Wu Rt Wt μ κa (joinCentre g r0) lam T P x) centrePoint)
        one (unit (lastPrecision T P x)) ⋏
      sign (fstT (evaluate (lastWindow g s₀ cc T P x) centrePoint)))
    -- the guards
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hs : Γ ⊢[PRAAx] le one s) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hEr : Γ ⊢[PRAAx] le one Er) (hld : Γ ⊢[PRAAx] le one ld) (hkv : Γ ⊢[PRAAx] le one kv)
    -- the last stage: the gap, and its failure at the next stage
    (gap : Γ ⊢[PRAAx] gapAbove (fstT (qsub (lastCentre g r0 T x) (boxRoot Ru r0 x Ku H S))) e F)
    (next : Γ ⊢[PRAAx] neg (gapAbove (fstT (qsub (inst2 (joinCentre g r0) (succ (scalarAt T x)) x)
      (boxRoot Ru r0 x Ku H S))) e F))
    -- the root is near the axis of the path, at the scale of the gap
    (near : Γ ⊢[PRAAx] sizeWithin (sndT (qsub (inst1 r0 x) (boxRoot Ru r0 x Ku H S))) h s)
    (hhe : Γ ⊢[PRAAx] le (h * F) (e * s))
    -- the scale
    (hG : Γ ⊢[PRAAx] le
      ((G + G) * (e * (two * scalarAt g.shiftDenominator x) + scalarAt g.shiftNumerator x * F))
      (F * (two * scalarAt g.shiftDenominator x)))
    -- the box
    (hN : Γ ⊢[PRAAx] length (inst1 Ru x) ≐ succ Ku)
    (hDH : Γ ⊢[PRAAx] le (D * S) (Er * H))
    -- the germ
    (far : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (lastCentre g r0 T x) e F)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hE : Γ ⊢[PRAAx] le
      (lu*polarRadius (inst1 Ru x) (inst1 Rt x) F M*unit (lastPrecision T P x))
      (E*(ld*(e*pw J (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))))))
    -- the anchor value
    (lamPos : Γ ⊢[PRAAx] positive (inst3 lam (scalarAt T x) (scalarAt P x) x))
    (lamUpper : Γ ⊢[PRAAx] bounded (inst3 lam (scalarAt T x) (scalarAt P x) x) lu ld)
    (lamLower : Γ ⊢[PRAAx] lower (inst3 lam (scalarAt T x) (scalarAt P x) x) ll ld)
    -- the dictionary
    (hq0 : Γ ⊢[PRAAx] inst1 q0 x ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (inst1 r0 x))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (inst1 r0 x)))
    (hκ : Γ ⊢[PRAAx] κ ≐ logMean f
      (rootSum (inst1 Ru x) (length (inst1 Ru x)) (chartOne (inst1 r0 x)))
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (chartOne (inst1 r0 x))))
    (hWu : Γ ⊢[PRAAx] weightsFrom (inst1 Wu x) (inst1 Ru x) (reciprocal f) (inst1 r0 x)
      (length (inst1 Ru x)))
    (hWt : Γ ⊢[PRAAx] weightsFrom (inst1 Wt x) (inst1 Rt x) (qnegative (reciprocal f)) (inst1 r0 x)
      (length (inst1 Rt x)))
    (farU0 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (inst1 r0 x) e F)
    (farU1 : Γ ⊢[PRAAx] factorsApart (inst1 Ru x) (chartOne (inst1 r0 x)) e F)
    (farT0 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (inst1 r0 x) e F)
    (farT1 : Γ ⊢[PRAAx] factorsApart (inst1 Rt x) (chartOne (inst1 r0 x)) e F)
    (far1 : Γ ⊢[PRAAx] lower (qsub (lastCentre g r0 T x) (chartOne (inst1 r0 x))) e F)
    -- the explicit part at `s = c − r0`
    (explicitPart : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.regular (inst1 K x) (qsub (inst1 rb x) (inst1 r0 x)) κ f
        (qsub (lastCentre g r0 T x) (inst1 r0 x))) Bc (unit (lastPrecision T P x)))
    (hB : Γ ⊢[PRAAx] le (lu*Bc) (B*ld))
    (weightPos : Γ ⊢[PRAAx] positive
      (ReferenceModelAlgebra.factor f (qsub (lastCentre g r0 T x) (inst1 r0 x))))
    (weightUpper : Γ ⊢[PRAAx] bounded
      (ReferenceModelAlgebra.factor f (qsub (lastCentre g r0 T x) (inst1 r0 x))) ku kv)
    (weightLower : Γ ⊢[PRAAx] lower
      (ReferenceModelAlgebra.factor f (qsub (lastCentre g r0 T x) (inst1 r0 x))) kl kv)
    -- the twisted sum
    (twisted : Γ ⊢[PRAAx] bounded
      (rootSum (inst1 Rt x) (length (inst1 Rt x)) (lastCentre g r0 T x)) Bt
      (unit (lastPrecision T P x)))
    -- the budget
    (budget : Γ ⊢[PRAAx] lt
      ((((one+E) + B) * (ld*kv) + (lu*ku) * Bt) * D +
        (ll*kl) * (rightCount (inst1 Ru x) (length (inst1 Ru x)) (lastCentre g r0 T x) * Er) *
          unit (lastPrecision T P x))
      ((ll*kl) * G * (unit (lastPrecision T P x) * D))) :
    Γ ⊢[PRAAx] φ := by
  have conds := join_stage_conditions g r0 (scalarAt T x) x (boxRoot Ru r0 x Ku H S) e F h s G he hF
    hs hw hv gap next near hhe hG
  have agree : Γ ⊢[PRAAx] distanceBounded (evaluate (lastWindow g s₀ cc T P x) centrePoint)
      (evaluate (inst3 (productProgram
          (polarProgram K rb q0 r0 Ru Wu Rt Wt μ (joinCentre g r0) degreeProgram)
          (anchorFamily κa lam)) (scalarAt T x) (scalarAt P x) x) centrePoint)
      one (unit (lastPrecision T P x)) := both.andE₁
  rw [product_program_at, polar_program_at, anchor_family_at] at agree
  have hc : Γ ⊢[PRAAx] canonical (inst2 (joinCentre g r0) (scalarAt T x) x) := by
    rw [join_centre_at]
    exact qadd_canonical _ _
  exact last_centre_sign_contradiction _ (inst1 K x) (inst1 rb x) (inst1 q0 x) κ f (inst1 r0 x)
    (inst1 Ru x) (inst1 Wu x) (inst1 Rt x) (inst1 Wt x) (lastCentre g r0 T x) (inst1 μ x)
    (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x) (inst1 κa x)
    (inst3 lam (scalarAt T x) (scalarAt P x) x)
    e F M J lu ld ll E (lastPrecision T P x) Bc B Bt ku kl kv G D Er
    (boxRightmost (inst1 Ru x) Ku (inst1 r0 x) H S) φ
    agree both.andE₂ he hF hJ hc far bnd hE hld lamPos lamUpper lamLower hq0 hκ hWu hWt farU0 farU1
    farT0 farT1 far1 hkv explicitPart hB weightPos weightUpper weightLower twisted hD hEr
    (lt_congr (.eqRefl _) hN.eqSymm
      (Order.lt_succ_of_le (box_rightmost_bound (inst1 Ru x) Ku (inst1 r0 x) H S)))
    conds.andE₁ conds.andE₂.andE₁ conds.andE₂.andE₂
    (join_right_separated g r0 (inst1 Ru x) Ku (scalarAt T x) x H S D Er hw hv hS hEr hDH
      (le_congr hN.eqSymm (.eqRefl _) (le_refl (succ Ku))) conds.andE₁)
    budget

#print axioms last_centre_sign_join

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LastCentreJoin
