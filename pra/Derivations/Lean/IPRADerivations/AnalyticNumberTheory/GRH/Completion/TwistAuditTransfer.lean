import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SegmentPositivityTwisted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorValueLipschitz

/-!
# From a margin of the twisted tables at one point and one stage to the rows at nearby points and all later stages

Notation of `SegmentPositivityTwisted`: `d` an odd prime prime to `q`, the twists
`e_o = entry (table q d) o`, `o ≤ count q`, at the level `q·d`, their scheduled tables
`C_{o,k} = ownTable (q·d) e_o J k` (the table of the scheduled stage `k + 1`), `A = anchor J`.
The input of the twisted bound is `twistRows q d J k z B M`: for every `o < count q + 1`,
`|C_{o,k}(z)| ≥ 1/B` and `|C_{o,k}'(z)| ≤ M`.

A margin at ALL points of a region and at ALL stages is not a bounded test. This module shows that
it follows from a bounded one: a margin `4/B` at ONE point `w` (a point of a certificate grid) and
ONE stage `ks` (the certificate stage) gives the rows at every canonical point `z` of the inner
disk with `|z − w| ≤ 1/Dn` and at every stage `k ≥ ks`, when

    `lipCap (q·d) J·B ≤ 2·Dn`     and     `comparisonBudget·B ≤ 2^v`,  `v + 526 ≤ ks + 1`.

Both steps are existing statements about the scheduled tables of an arbitrary level `Q` and a live
ordinal `b`, applied at `Q = q·d`, `b = e_o` (`PrimeRemainderTwistValidity.twist_table_live`):

* the point: `RetainedTaylorValueLipschitz.scheduled_distance` (`|C(w) − C(z)| ≤ cap Q J/Dn` for
  `|w − z| ≤ 1/Dn`, at any stage; `lipCap Q J = derivativeCap Q J·(outerNumerator J + 1)` is that
  `cap`);
* the stage: `RetainedTaylorOuterBound.scheduled_degree_refinement`
  (`|C_k(z) − C_{ks}(z)| ≤ comparisonBudget/2^v` for `v + 526 ≤ ks + 1 ≤ k + 1`);
* the slope: `RetainedTaylorUniformDerivativeBound.split_source_derivative_bounded`
  (`|C_k'(z)| ≤ derivativeCap Q J` at every stage).

Results (arbitrary terms, arbitrary context):

* `lip_cap_positive`: `1 ≤ lipCap Q J`.
* `table_transfer`: for a level `Q ≥ 1` and a live ordinal `b`: `|C_{ks}(w)| ≥ 4/B` gives
  `|C_k(z)| ≥ 1/B` and `|C_k'(z)| ≤ derivativeCap Q J`.
* `passRow`, `passRows`: the certificate at one point, `|C_{o,ks}(w)| ≥ 4/B` for every
  `o < count q + 1` (the test `lower (evaluate (ownTable (q·d) e_o J ks) w) 4 B`), `pass_at`.
* `twist_row_of_pass`: `table_transfer` at the twist of one ordinal.
* `rows_of_pass`: **`passRows q d J ks w B` gives `twistRows q d J k z B M`** for every stage
  `k ≥ ks` and every canonical `z` of the inner disk within `1/Dn` of `w`, `M ≥ derivativeCap (q·d) J`.
* `twisted_sum_uniform`: `twistRows` at `z` and `2B ≤ 2^(k+1)` give
  `|Σ_t(z)| ≤ (count q + 1)·(2·M·B + 1)`, a bound without the stage.
* `twisted_sum_of_pass`: the composition.

Not proved here (explicit hypotheses): the certificate `passRows` at the point `w` (the analytic
content of the twist choice: that some prime of the class passes at every point of a grid); that
every point `z` where the rows are needed is within `1/Dn` of a point `w` where the certificate
holds (the rounding to a grid); canonicity and the position of `z`, `w` in the inner disk
`|·| ≤ anchor J − 1/64`; the conditions on `q`, `d`; the three displayed inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistAuditTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive bounded_radius_mono
  bounded_radius_mono_one)
open GaussianRationalHorner (evaluate canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open QuarticTaylorCoefficientProgram (anchor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator magnitude radius_numerators)
open RetainedTaylorUniformDerivativeBound (derivativeCap split_source_derivative_bounded)
open RetainedTaylorScheduledDegreeRefinement (comparisonBudget)
open FarRightSums (ownTable twistedRoots)
open MarginFamilyCharacters (subst_ownTable)
open FloorFromMarginFactor (lower_transfer)
open SegmentPositivityTwisted (twistRow twistRows twistedNum twisted_bound_rows coprimeTo
  subst_coprimeTo subst_table)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-! ### The constants -/

/-- The Lipschitz constant of the scheduled tables of the level `Q` on the inner disk of the chart
`J` (`RetainedTaylorValueLipschitz.cap`): `derivativeCap Q J·(outerNumerator J + 1)`. -/
def lipCap (Q J : PTm n) : PTm n := derivativeCap Q J*outerNumerator J+derivativeCap Q J

ipra_subst lipCap

/-- The numerator of the comparison of two stages (`comparisonBudget`), as a constant with a
substitution lemma. -/
def stageBudget : PTm n := comparisonBudget

ipra_subst stageBudget [comparisonBudget, NonprincipalTaylorCoefficientCauchy.cauchyBudget,
  CharacterRootPhaseCutoffs.productBudget, PTm.subst_num]

theorem lip_cap_positive (Q J : PTm n) : Γ ⊢[PRAAx] le one (lipCap Q J) := by
  have hmag : Γ ⊢[PRAAx] le one (magnitude Q J) :=
    le_trans (le_add_left one _) (RetainedTaylorOuterBudget.corrected_outer_cap_le_magnitude Q J)
  have hR : Γ ⊢[PRAAx] le one (outerNumerator J) := (radius_numerators J).andE₁
  have hX : Γ ⊢[PRAAx] le one (derivativeCap Q J) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hmag hR) hR
  exact le_trans hX (le_add_left _ _)

theorem stage_budget_positive : Γ ⊢[PRAAx] le one (stageBudget : PTm n) :=
  le_trans (le_add_right one _) (le_add_left _ _)

/-! ### One table -/

/-- **One scheduled table: from a margin at one point and one stage to a margin and a slope cap at
a nearby point and a later stage.** -/
theorem table_transfer (Q b J ks k v z w B Dn : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hb : Γ ⊢[PRAAx] lt b (count Q))
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks k)
    (hzc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hwc : Γ ⊢[PRAAx] canonical w) (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (near : Γ ⊢[PRAAx] distanceBounded w z one Dn)
    (space : Γ ⊢[PRAAx] le (lipCap Q J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (pass : Γ ⊢[PRAAx] lower (evaluate (ownTable Q b J ks) w) (num 4) B) :
    Γ ⊢[PRAAx] lower (evaluate (ownTable Q b J k) z) one B ⋏
      bounded (deriv (ownTable Q b J k) z) (derivativeCap Q J) one := by
  have srcz : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source Q b J z :=
    .andI hQ (.andI hb (.andI hzc hz))
  have srcw : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source Q b J w :=
    .andI hQ (.andI hb (.andI hwc hw))
  -- the point
  have lip : Γ ⊢[PRAAx] distanceBounded (evaluate (ownTable Q b J ks) w)
      (evaluate (ownTable Q b J ks) z) (lipCap Q J) Dn :=
    RetainedTaylorValueLipschitz.scheduled_distance Q b J (succ ks) z w Dn srcz srcw hDn near
  have room1 : Γ ⊢[PRAAx] le (two*(lipCap Q J*B)) (num 4*Dn) := by ipra_le! with [space]
  have atZ : Γ ⊢[PRAAx] lower (evaluate (ownTable Q b J ks) z) (num 4) (two*B) :=
    lower_transfer _ _ (num 4) B (lipCap Q J) Dn hB (lip_cap_positive Q J) hDn pass lip room1
  -- the stage
  have ref : Γ ⊢[PRAAx] distanceBounded (evaluate (ownTable Q b J k) z)
      (evaluate (ownTable Q b J ks) z) stageBudget (unit v) :=
    RetainedTaylorOuterBound.scheduled_degree_refinement Q b J (succ ks) (succ k) v z hQ hb hv
      (Common.succ_le_succ hk) hzc hz
  have h2B : Γ ⊢[PRAAx] le one (two*B) := Common.one_le_mul _ _ Common.one_le_two hB
  have room2 : Γ ⊢[PRAAx] le (two*(stageBudget*(two*B))) (num 4*unit v) := by
    ipra_le! with [stage]
  have atK : Γ ⊢[PRAAx] lower (evaluate (ownTable Q b J k) z) (num 4) (two*(two*B)) :=
    lower_transfer _ _ (num 4) (two*B) stageBudget (unit v) h2B stage_budget_positive
      (unit_positive v) atZ (distance_symmetric _ _ _ _ (unit_positive v) ref) room2
  have h4B : Γ ⊢[PRAAx] le one (two*(two*B)) := Common.one_le_mul _ _ Common.one_le_two h2B
  have fit : Γ ⊢[PRAAx] le (one*(two*(two*B))) (num 4*B) := by ipra_le!
  exact .andI
    (JoinNoGoOrder.lower_mono _ (num 4) (two*(two*B)) one B h4B hB atK fit)
    (split_source_derivative_bounded Q b J k z hQ hb hz)

/-! ### The certificate at one point -/

/-- The table of the twist of the ordinal `o` has the margin `4/B` at `w`, at the stage `ks`. -/
def passRow (q d J ks w B o : PTm n) : Fm PTm n :=
  lower (evaluate (ownTable (q*d) (entry (table q d) o) J ks) w) (num 4) B

ipra_subst passRow [subst_ownTable, subst_entry, subst_table, PTm.subst_num]

/-- **The certificate at one point**: every twisted table has the margin `4/B` at `w`, at the
stage `ks`. A bounded statement about stored Gaussian rationals. -/
def passRows (q d J ks w B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (count (Syn.shift q))) ⟶
    passRow (Syn.shift q) (Syn.shift d) (Syn.shift J) (Syn.shift ks) (Syn.shift w) (Syn.shift B)
      (var 0))

ipra_subst passRows [Syn.subst_shift, Syn.shift_subst, GeneratedExponentTables.subst_count]

theorem pass_at (q d J ks w B o : PTm n) (H : Γ ⊢[PRAAx] passRows q d J ks w B)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q))) : Γ ⊢[PRAAx] passRow q d J ks w B o := by
  ipra_elim H at o with [ho] using [passRows, GeneratedExponentTables.subst_count]

/-- **One twisted table: from the certificate to the row.** -/
theorem twist_row_of_pass (q d J ks k v z w B M Dn o : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks k)
    (hzc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hwc : Γ ⊢[PRAAx] canonical w) (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (near : Γ ⊢[PRAAx] distanceBounded w z one Dn)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) M)
    (pass : Γ ⊢[PRAAx] passRow q d J ks w B o) :
    Γ ⊢[PRAAx] twistRow q d J k z B M o := by
  have hqd : Γ ⊢[PRAAx] le one (q*d) := by
    ipra_pos [hq, LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd]
  have live : Γ ⊢[PRAAx] lt (entry (table q d) o) (count (q*d)) :=
    (twist_table_live q d o hq hd hpar hc ho).andE₁
  have t := table_transfer (q*d) (entry (table q d) o) J ks k v z w B Dn
    (Common.pos_of_one_le hqd) live hv hk hzc hz hwc hw hB hDn near space stage pass
  exact .andI t.andE₁ (bounded_radius_mono_one hM t.andE₂)

/-! ### The rows -/

/-- **The rows of the twisted tables at a point near a certified point, at every later stage.** -/
theorem rows_of_pass (q d J ks k v z w B M Dn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks k)
    (hzc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hwc : Γ ⊢[PRAAx] canonical w) (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (near : Γ ⊢[PRAAx] distanceBounded w z one Dn)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) M)
    (pass : Γ ⊢[PRAAx] passRows q d J ks w B) :
    Γ ⊢[PRAAx] twistRows q d J k z B M := by
  have hc' : Γ ⊢[PRAAx] coprimeTo q d := hc
  unfold twistRows
  ipra_enter [ho] with [hq, hd, hpar, hc', hv, hk, hzc, hz, hwc, hw, hB, hDn, near, space, stage,
      hM, pass]
    using [AnalyticNumberTheory.Fermat.subst_prime, subst_coprimeTo, subst_unit,
      GeneratedExponentTables.subst_count, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
      RetainedTaylorDegreeBudget.subst_innerNumerator,
      RetainedTaylorUniformDerivativeBound.subst_derivativeCap, subst_lipCap, subst_stageBudget,
      subst_passRows]
  exact twist_row_of_pass _ _ _ _ _ _ _ _ _ _ _ (var 0) hq hd hpar hc' ho hv hk hzc hz hwc hw hB
    hDn near space stage hM (pass_at _ _ _ _ _ _ (var 0) pass ho)

/-! ### The twisted root sum, without the stage -/

/-- **The twisted root sum at a point with the rows, bounded without the stage**:
`|Σ_t(z)| ≤ (count q + 1)·(2·M·B + 1)`. -/
theorem twisted_sum_uniform (q d J kt z B M : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hpar : Γ ⊢[PRAAx] par d ≐ one)
    (hc : Γ ⊢[PRAAx] gcd q d ≐ one) (hk : Γ ⊢[PRAAx] le (num 550) kt)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) (hB : Γ ⊢[PRAAx] le one B)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kt)))
    (rows : Γ ⊢[PRAAx] twistRows q d J kt z B M) :
    Γ ⊢[PRAAx] bounded (rootSum (twistedRoots q d J kt) (length (twistedRoots q d J kt)) z)
      (succ (count q)*(two*M*B+one)) one := by
  have h2 : Γ ⊢[PRAAx] le (M*B*(two*B)) (M*B*unit (succ kt)) := mul_le_mul_left (M*B) small
  have inner : Γ ⊢[PRAAx] le (M*B*unit (succ kt)+(two*B+M*(two*B*B)))
      ((two*M*B+one)*unit (succ kt)) := by ipra_le! with [small, h2]
  have outer := mul_le_mul_left (succ (count q)) inner
  have hrad : Γ ⊢[PRAAx] le (twistedNum q kt B M*one)
      (succ (count q)*(two*M*B+one)*unit (succ kt)) := by
    unfold twistedNum
    ipra_le! with [outer]
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (le_refl one) hrad
    (twisted_bound_rows q d J kt z B M hq hd hpar hc hk hz hB small rows)

/-- **The twisted root sum at a point near a certified point, at every later stage.** -/
theorem twisted_sum_of_pass (q d J ks k v z w B M Dn : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hpar : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hv : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (succ ks)) (hk : Γ ⊢[PRAAx] le ks k)
    (h550 : Γ ⊢[PRAAx] le (num 550) k) (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k)))
    (hzc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hza : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (hwc : Γ ⊢[PRAAx] canonical w) (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 128))
    (hB : Γ ⊢[PRAAx] le one B) (hDn : Γ ⊢[PRAAx] le one Dn)
    (near : Γ ⊢[PRAAx] distanceBounded w z one Dn)
    (space : Γ ⊢[PRAAx] le (lipCap (q*d) J*B) (two*Dn))
    (stage : Γ ⊢[PRAAx] le (stageBudget*B) (unit v))
    (hM : Γ ⊢[PRAAx] le (derivativeCap (q*d) J) M)
    (pass : Γ ⊢[PRAAx] passRows q d J ks w B) :
    Γ ⊢[PRAAx] bounded (rootSum (twistedRoots q d J k) (length (twistedRoots q d J k)) z)
      (succ (count q)*(two*M*B+one)) one :=
  twisted_sum_uniform q d J k z B M hq hd hpar hc h550 hza hB small
    (rows_of_pass q d J ks k v z w B M Dn hq hd hpar hc hv hk hzc hz hwc hw hB hDn near space
      stage hM pass)

#print axioms table_transfer
#print axioms rows_of_pass
#print axioms twisted_sum_uniform
#print axioms twisted_sum_of_pass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistAuditTransfer
