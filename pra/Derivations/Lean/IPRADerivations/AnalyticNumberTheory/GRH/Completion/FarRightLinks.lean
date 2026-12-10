import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksRightStrip
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridConcrete
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformDerivativeBound
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorPrimeVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalNonprincipalCenter
import IPRADerivations.Foundations.PowerTactics

/-!
# The existing links of the far-right identity, in the form of `FarRightPoint.far_right_point`

`FarRightPoint.far_right_point` takes the links of the chain as hypotheses. This module derives each
of these hypotheses from the existing theorem it is an instance of, so that the shapes are checked
against the sources.

* `table_link` (arbitrary terms): for a nonprincipal ordinal `o` of a level `q`, at the vertex
  `z = centeredVertex J b H a j` with `2b ≤ a ≤ 4b`, `j ≤ 2bH`, `H ≤ J + 8`, stage `k ≥ 550`,

      `|C'(z)/C(z) − Σ_i 1/(z − R_i)| ≤ (8 + derivativeCap q J·128)/2^(k+1)`,

  `C = FarRightSums.ownTable q o J k`, `R = FarRightSums.ownRoots q o J k`. It is
  `TubeMarksRightStrip.right_strip_log_derivative` with three of its hypotheses discharged: the split
  succeeds at every stage `k ≥ 550` (`RetainedHorizontalNonprincipalCenter.split_success`), and the
  vertex is in the inner disk `|z| ≤ innerNumerator J/128` of the tables
  (`ChangedLevelTaylorPrimeVertex.taylor_source_at_vertex`), which gives the disk `|z| ≤ anchor J`
  (`RetainedTaylorSplitQuotientError.report_anchor_disk`) and the uniform slope
  `|C'(z)| ≤ derivativeCap q J`
  (`RetainedTaylorUniformDerivativeBound.split_source_derivative_bounded`).
* `mellinQuadrature q d a b j H m`: the Mellin prime quadrature `Q_d` of the twisted source on the
  grid `DecayGridConcrete.decayGrid q d a b j H m`.
* `window_link` (programs of one variable): `DecayGridConcrete.mellin_against_twisted_concrete` with
  the Taylor stage written as a successor, `twistStage r q d J b ≐ k + 1`:

      `|(count q + 1)·Q_d − I·((characterSum q J (k+1) z + principalName) − twistedCharacterSum q d J (k+1) z)| ≤ 2^-m`.

* `atom_bound`: `|I| ≤ b⁴` for the atom factor `I = 1/(s(s − 1))` of the Mellin point
  (`MellinBridgePower.atom_factor_bound`, `DecayGridPoint.point_ready`).
* `natural_inverse`, `natural_reciprocal_bound`: `f·(1/f) ≐ 1` and `|1/f| ≤ 1` for the Gaussian
  rational `f = naturalPoint (c + 1)` of a positive natural number (the number of characters).

* `stage_large`, `tableStage`, `table_stage_succ`, `table_stage_large`: the Taylor stage
  `twistStage r q d J b` of the Mellin identity is at least `551`; it is the successor of
  `tableStage r q d J b ≥ 550`.

Not proved here (named hypotheses): in `table_link` the position of the vertex and `550 ≤ k`; in
`window_link` the point, level and twist conditions of
`mellin_against_twisted_concrete` and the equation `twistStage … ≐ succ k`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightLinks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorUniformDerivativeBound (derivativeCap split_source_derivative_bounded)
open ChangedLevelTaylorPrimeVertex (taylor_source_at_vertex)
open TubeMarksRightStrip (right_strip_log_derivative)
open MellinBridgePower (mellinPoint atomFactor atom_factor_bound)
open MellinTwistModel (twistBody twistedCharacterSum)
open MellinTwistPrincipal (principalName)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open PrimeWindowTowerCharactersSum (characterSum quotientBody)
open DecayGridConcrete (decayGrid decayPoint decayPrecision mellin_against_twisted_concrete)
open DecayGridPoint (point_ready)
open DecayScheduleFeasible (decayCutoff)
open TwistScheduleSmall (twistStage)
open SplitLogDerivModel (logValue)
open FarRightSums (ownTable ownRoots)

/-! ### One table on the right strip -/

section Table

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A nonprincipal table against its split on the right strip, with the uniform slope.** -/
theorem table_link (q o J k b H a j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hleft : Γ ⊢[PRAAx] le (two*b) a)
    (hright : Γ ⊢[PRAAx] le a (num 4*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] distanceBounded (logValue (ownTable q o J k) (centeredVertex J b H a j))
      (rootSum (ownRoots q o J k) (length (ownRoots q o J k)) (centeredVertex J b H a j))
      (num 8+derivativeCap q J*(num 8*(two*num 8))) (unit (succ k)) := by
  have hq1 : Γ ⊢[PRAAx] le one q := le_congr (.eqRefl _) hq.eqSymm (Common.one_le_succ (pred q))
  have hl : Γ ⊢[PRAAx] le b (num 32*a) :=
    le_trans (le_trans (le_of_eq_add (d := b) (by ipra_ring)) hleft)
      (le_of_eq_add (d := num 31*a) (by ipra_ring))
  have inner := (taylor_source_at_vertex q o J b H a j hq1 ho hb hl hright hj hH).andE₂.andE₂.andE₂
  exact right_strip_log_derivative q o J k b H a j (derivativeCap q J) hq ho hb hleft hright hj hH hk
    (RetainedHorizontalNonprincipalCenter.split_success q o J k hq1 ho hk)
    (RetainedTaylorSplitQuotientError.report_anchor_disk J _ inner)
    (split_source_derivative_bounded q o J k (centeredVertex J b H a j) hq ho inner)

/-- **The atom factor of the Mellin point is at most `b⁴`.** -/
theorem atom_bound (a b j H : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] bounded (atomFactor (mellinPoint a b j (b*H) b) (b*b)) (b*b*(b*b)) one :=
  atom_factor_bound _ _ (point_ready a b j H hb ha).andE₁ (point_ready a b j H hb ha).andE₂.andE₁

/-! ### The number of characters -/

/-- `|count + 1| ≥ 1` for the Gaussian rational of a positive natural number. -/
theorem natural_lower (c : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
      (StandardGaussianFiniteFolds.naturalPoint (succ c)) one one := by
  have e := GaussianFieldTactics.normSq_code_ofNat_re (Γ := Γ) (succ c)
  exact GaussianRationalLowerBounds.lower_from_representation _ _ one one one (le_refl _) (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents _ one (le_refl one))
    (le_congr (by ipra_ring) ((congrMul (.eqRefl (one*one)) e).eqTrans (by ipra_ring)).eqSymm
      (Common.one_le_mul _ _ (Common.one_le_succ c) (Common.one_le_succ c)))

/-- `f·(1/f) ≐ 1` for `f = c + 1`. -/
theorem natural_inverse (c : PTm n) :
    Γ ⊢[PRAAx] qmul (StandardGaussianFiniteFolds.naturalPoint (succ c))
      (GaussianRationalReciprocal.reciprocal (StandardGaussianFiniteFolds.naturalPoint (succ c))) ≐
      GaussianRationalReciprocal.qone :=
  GaussianRationalLowerBounds.reciprocal_identity_of_lower _ one one (le_refl _) (le_refl _)
    (natural_lower c)

/-- `|1/f| ≤ 1` for `f = c + 1`. -/
theorem natural_reciprocal_bound (c : PTm n) :
    Γ ⊢[PRAAx] bounded
      (GaussianRationalReciprocal.reciprocal (StandardGaussianFiniteFolds.naturalPoint (succ c)))
      one one :=
  GaussianRationalLowerBounds.inverse_bound _ one one (le_refl _) (le_refl _) (natural_lower c)

/-! ### The stage -/

/-- **The Taylor stage of the Mellin identity is at least `551`** (each of its two summands contains
the clock `+ 543` of the evaluation names). -/
theorem stage_large (r q d J b : PTm n) : Γ ⊢[PRAAx] le (num 551) (twistStage r q d J b) := by
  unfold twistStage StageOneOverlapLogDerivative.taylorStage RetainedTaylorEvaluationName.clock
  ipra_le!

/-- The stage of the splits: `tableStage r q d J b + 1 = twistStage r q d J b`. -/
def tableStage (r q d J b : PTm n) : PTm n := num 550+monus (twistStage r q d J b) (num 551)

theorem table_stage_succ (r q d J b : PTm n) :
    Γ ⊢[PRAAx] twistStage r q d J b ≐ succ (tableStage r q d J b) :=
  (eq_add_of_le (stage_large r q d J b)).eqTrans (by unfold tableStage; ipra_ring)

theorem table_stage_large (r q d J b : PTm n) : Γ ⊢[PRAAx] le (num 550) (tableStage r q d J b) :=
  le_add_right _ _

end Table

/-! ### The window quadrature against the tables -/

/-- The Mellin prime quadrature `Q_d` of the twisted source on the concrete grid of
`DecayGridConcrete`. -/
def mellinQuadrature (q d a b j H m : PTm 1) : PTm 1 :=
  sum (nodeBody (decayGrid q d a b j H m) (decayPoint q d a b j H m) (mellinPoint a b j (b*H) b)
      (b*b))
    (panels (decayGrid q d a b j H m) (pw (decayCutoff q b b m) b) (var 0)) (var 0)

variable {Γ : List (Fm PTm 1)}

theorem mellin_quadrature_canonical (q d a b j H m : PTm 1) :
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (mellinQuadrature q d a b j H m) :=
  GaussianRationalFiniteSum.sum_canonical _ _ _

/-- **The twisted Mellin identity on the Taylor tables at a successor stage.** -/
theorem window_link (q d J a b H j m k : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hstage : Γ ⊢[PRAAx] twistStage (decayPrecision q d a b j H m) q d J b ≐ succ k) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (mellinQuadrature q d a b j H m))
      (qmul (atomFactor (mellinPoint a b j (b*H) b) (b*b))
        (qsub (qadd (characterSum q J (succ k) (centeredVertex J b H a j))
            (principalName q a b j H (binaryLength (b*b*(b*b))+succ m)))
          (twistedCharacterSum q d J (succ k) (centeredVertex J b H a j))))
      one (unit m) := by
  have h := mellin_against_twisted_concrete (Γ := Γ) q d J a b H j m hq hd ho hc hb ha h3 hj hH
  have eu : Γ ⊢[PRAAx]
      characterSum q J (twistStage (decayPrecision q d a b j H m) q d J b)
        (centeredVertex J b H a j) ≐ characterSum q J (succ k) (centeredVertex J b H a j) :=
    GaussianRationalFiniteSum.sum_index_congr quotientBody (.eqRefl _)
      (Common.congrPairT (.eqRefl _) (Common.congrPairT (.eqRefl _)
        (Common.congrPairT hstage (.eqRefl _))))
  have et : Γ ⊢[PRAAx]
      twistedCharacterSum q d J (twistStage (decayPrecision q d a b j H m) q d J b)
        (centeredVertex J b H a j) ≐ twistedCharacterSum q d J (succ k) (centeredVertex J b H a j) :=
    GaussianRationalFiniteSum.sum_index_congr twistBody (.eqRefl _)
      (Common.congrPairT (.eqRefl _) (Common.congrPairT (.eqRefl _)
        (Common.congrPairT hstage (.eqRefl _))))
  exact distance_congr (.eqRefl _)
    (qmul_congr (.eqRefl _) (qsub_congr (qadd_congr eu (.eqRefl _)) et)) (.eqRefl _) (.eqRefl _) h

#print axioms table_link
#print axioms table_stage_succ
#print axioms natural_inverse
#print axioms natural_reciprocal_bound
#print axioms window_link

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightLinks
