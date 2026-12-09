import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistModel
import IPRADerivations.Foundations.PowerTactics

/-!
# The twisted class sum against the Dirichlet names, for every `Re s > 1`

`StageOneOverlapClassSum.euler_head_against_log_derivative` compares the finite Euler head of a
nonprincipal character with the negative logarithmic derivative `−P'/P` of its retained Taylor
table. It does so in two steps: the Euler head against the strict-right progression quotient name
`quotientF` (the Gaussian name of `−L'/L(s,χ) = Σ Λ(m)χ(m)m^{-s}`), and that name against the Taylor
table. Only the second step uses the chart of the tables (`a ≤ 3b`, and `a ≤ 4b` for values). This
module keeps the first step alone, so that every statement holds at all points

  `s = a/b + i·(j − bH)/b`,   `b < a`,

with no upper bound on the real part and no bound on the ordinate (`j`, `H` arbitrary):

* `charName q o s a b j u = quotientF_s(quotientData q o a b j u b)`, the name at precision `s` of
  `−L'/L(a/b + i(j − u)/b, χ_o)` for the character `o` of level `q`.
* `euler_head_against_name`: on the common schedule of `StageOneOverlapClassSum`
  (`X = headCutoff r b`, `p = headPrecision r b`, root clock `headClock r a b j (bH) b`), the finite
  Euler head of a nonprincipal ordinal `o < count q` is within `3/2^r` of `charName q o s a b j (bH)`,
  `s = nameClock r b` (in fact within `2/2^r`; the constant `3` keeps the error terms of the Taylor
  version, so that its schedule lemmas apply unchanged).
* `twistedNameModel q d s a b j u P = Σ_{o<count q} (charName q o − charName (q·d) e_o) + (P − charName (q·d) e_C)`,
  `e_o = entry (table q d) o` the ordinal at level `q·d` of the twist `χ_o·(·|d)`, `C = count q`.
* `name_model_split`: `twistedNameModel … P = (characterNames q s a b j u + P) − twistedNames q d s a b j u`,
  `characterNames = Σ_{o<count q} charName q o`, `twistedNames = Σ_{o ≤ count q} charName (q·d) e_o`.
* `signed_against_name_model`: the paired character columns on the common schedule are within
  `(6·count q + 3)/2^r` (`MellinTwistClassSum.columnError q`) of `twistedNameModel` with `P` the
  principal Euler prefix (`d` an odd prime coprime to `q`).
* `residue_against_name_model`: the residue sum of the twisted Mellin quadrature is within
  `(signedError q X·2^r + columnError q·2^{s'})/(2^{s'}·2^r)` of the same model, exactly the error
  of `MellinTwistClassSum.residue_against_model`, without the stage hypotheses and without `a ≤ 3b`.

Not proved here: the two clock inequalities `htw`, `hrel` of `residue_against_name_model` are
explicit hypotheses (as in `residue_against_model`; `TwistScheduleErrors` discharges them). The
principal prefix `P` is not compared with an analytic object here (`MellinTwistPrincipal` does it
for every `b < a`). The names are not compared with the Taylor tables (that comparison,
`StageOneOverlapLogDerivative.logarithmic_derivative_against_progression`, needs `a ≤ 3b`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightNames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same
  distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnSumBody columnFirst column_sum_at)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMatrixFiniteSums (negativeBody sum_negative)
open GaussianRationalMetric (distanceBounded qsub subst_qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinTwistClassSum (signedError columnError residue_against_signed)
open PrimeRemainderComplexFiniteEuler (weightBody weightData)
open PrimeRemainderDirectTwistedFubini (matrix parameters character_first_eq)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open RawCharacterFractionalLogName (characterClock data nameF source)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedEulerFixedGapQuotientBudget (costCap cost_le_cap)
open RetainedEulerLogarithmicDerivative (quotientData quotientF sampled_quotient)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerProduct (eulerHead)
open StageOneOverlapClassSum (headCutoff headPrecision headClock nameClock)
open StageOneOverlapLogDerivative (comparisonCost progressionPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The name of one character -/

ipra_subst RetainedEulerLogarithmicDerivative.quotientData [RetainedFractionalNameInverse.witness,
  RetainedMobiusRightStripLower.denominatorLinear, GaussianDyadicPrefixBounds.subst_capLinear,
  GaussianRootSchedule.subst_binaryLength, one, two, PTm.subst_mul, PTm.subst_num, PTm.subst_succ,
  PTm.subst_zero]

/-- The name at precision `s` of `−L'/L(a/b + i(j − u)/b, χ_o)`, `χ_o` the character `o` of level `q`. -/
def charName (q o s a b j u : PTm n) : PTm n := ap2 quotientF s (quotientData q o a b j u b)

ipra_subst charName [subst_quotientData, subst_ap2]

private theorem paid (r b s : PTm n) (h : Γ ⊢[PRAAx] le (progressionPrecision r b) s) :
    Γ ⊢[PRAAx] le (comparisonCost b*unit r) (unit s) :=
  le_trans (le_congr (mul_comm (unit r) _) (pw_add two r (binaryLength (comparisonCost b))).eqSymm
    (mul_le_mul_left (unit r) (binary_length_correct (comparisonCost b)).andE₁))
    (unit_monotone (le_trans (le_add_right _ _) h))

private theorem cap_le (b : PTm n) : Γ ⊢[PRAAx] le (costCap b b) (comparisonCost b) := by
  unfold comparisonCost; ipra_le!

private theorem divisor_le (b : PTm n) :
    Γ ⊢[PRAAx] le (two*denominatorLinear b) (comparisonCost b) := by
  unfold comparisonCost StageOneOverlapLogDerivative.divisor; ipra_le!

/-- **One character, against its name.** The finite Euler head of a nonprincipal ordinal on the
common schedule is within `3/2^r` of the name of `−L'/L(s, χ_o)`, for every `b < a`. -/
theorem euler_head_against_name (r q o a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] distanceBounded
      (eulerHead q o (characterClock (headPrecision r b)) (headPrecision r b) (headClock r a b j (b*H) b)
        (headPrecision r b) a b j (b*H) b (headCutoff r b))
      (charName q o (nameClock r b) a b j (b*H)) (num 3) (unit r) := by
  let s := nameClock r b
  have hs : Γ ⊢[PRAAx] source q o a b b := .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have hU := unit_positive (Γ := Γ) r
  have hS := unit_positive (Γ := Γ) s
  have late : Γ ⊢[PRAAx] le (progressionPrecision r b) s :=
    RetainedEulerQuotientSchedule.observation_later _ _ _
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (by ipra_le!) (by ipra_le! with [mul_le_mul_left b ha])
  have big : Γ ⊢[PRAAx] le (comparisonCost b) (unit s) := by
    ipra_le! with [mul_le_mul_left (comparisonCost b) hU, paid r b s late]
  have named : Γ ⊢[PRAAx] distanceBounded
      (quotient (ap2 nameF s (data q o a b j (b*H) b one)) (ap2 nameF s (data q o a b j (b*H) b zero)))
      (ap2 quotientF s (quotientData q o a b j (b*H) b)) one (unit r) :=
    distance_radius_mono _ _ _ _ one (unit r) hS hU
      (le_congr (.eqRefl _) (one_mul _).eqSymm
        (le_trans (mul_le_mul_right (unit r) (le_trans (cost_le_cap q o a b b j (b*H) b hs hb gap) (cap_le b)))
          (paid r b s late)))
      (sampled_quotient s q o a b j (b*H) b hs (le_trans (divisor_le b) big))
  exact distance_radius_mono_same hU (show Γ ⊢[PRAAx] le (one+one) (num 3) by ipra_le!)
    (distance_triangle_same _ _ _ _ _ _ hU
      (RetainedEulerQuotientSchedule.approximation q o a b j (b*H) b (progressionPrecision r b) (unit r) hs hU)
      named)

/-! ### The model bodies -/

/-- The packed data `(q, d, s, a, b, j, u)` of the name bodies. -/
def nameModelData (q d s a b j u : PTm n) : PTm n :=
  pairT (pairT q d) (pairT s (pairT a (pairT b (pairT j u))))

ipra_subst nameModelData [subst_pairT]

/-- At the ordinal `o`: the name of the character `o` of level `q`. -/
def ownNameBody : PTm 2 :=
  let y := var 1
  charName (fstT (fstT y)) (var 0) (fstT (sndT y)) (fstT (sndT (sndT y))) (fstT (sndT (sndT (sndT y))))
    (fstT (sndT (sndT (sndT (sndT y))))) (sndT (sndT (sndT (sndT (sndT y)))))

/-- At the ordinal `o`: the name of its twist `e_o` at level `q·d`. -/
def twistNameBody : PTm 2 :=
  let y := var 1
  let q := fstT (fstT y)
  let d := sndT (fstT y)
  charName (q*d) (entry (table q d) (var 0)) (fstT (sndT y)) (fstT (sndT (sndT y))) (fstT (sndT (sndT (sndT y))))
    (fstT (sndT (sndT (sndT (sndT y))))) (sndT (sndT (sndT (sndT (sndT y)))))

/-- At the ordinal `o`: the name of `o` minus the name of its twist. -/
def nameModelBody : PTm 2 := qsub ownNameBody twistNameBody

private theorem projections (q d s a b j u : PTm n) :
    let y := nameModelData q d s a b j u
    (Γ ⊢[PRAAx] fstT (fstT y) ≐ q) ∧ (Γ ⊢[PRAAx] sndT (fstT y) ≐ d) ∧ (Γ ⊢[PRAAx] fstT (sndT y) ≐ s) ∧
      (Γ ⊢[PRAAx] fstT (sndT (sndT y)) ≐ a) ∧ (Γ ⊢[PRAAx] fstT (sndT (sndT (sndT y))) ≐ b) ∧
      (Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT y)))) ≐ j) ∧
      (Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT y)))) ≐ u) := by
  intro y
  have e1 : Γ ⊢[PRAAx] fstT y ≐ pairT q d := fst_pair _ _
  have e2 : Γ ⊢[PRAAx] sndT y ≐ pairT s (pairT a (pairT b (pairT j u))) := snd_pair _ _
  have e3 : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT a (pairT b (pairT j u)) := (congrSnd e2).eqTrans (snd_pair _ _)
  have e4 : Γ ⊢[PRAAx] sndT (sndT (sndT y)) ≐ pairT b (pairT j u) := (congrSnd e3).eqTrans (snd_pair _ _)
  have e5 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT y))) ≐ pairT j u := (congrSnd e4).eqTrans (snd_pair _ _)
  exact ⟨(congrFst e1).eqTrans (fst_pair _ _), (congrSnd e1).eqTrans (snd_pair _ _),
    (congrFst e2).eqTrans (fst_pair _ _), (congrFst e3).eqTrans (fst_pair _ _),
    (congrFst e4).eqTrans (fst_pair _ _), (congrFst e5).eqTrans (fst_pair _ _),
    (congrSnd e5).eqTrans (snd_pair _ _)⟩

theorem own_name_at (o q d s a b j u : PTm n) :
    Γ ⊢[PRAAx] inst2 ownNameBody o (nameModelData q d s a b j u) ≐ charName q o s a b j u := by
  obtain ⟨eq,-,es,ea,eb,ej,eu⟩ := projections (Γ := Γ) q d s a b j u
  have read := (show Γ ⊢[PRAAx] _ by
    ipra_congr (charName (var 0) (var 6) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 7)
      with [eq,es,ea,eb,ej,eu,.eqRefl o] using [subst_charName])
  simpa only [ownNameBody,inst2,subst_charName,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using read

theorem twist_name_at (o q d s a b j u : PTm n) :
    Γ ⊢[PRAAx] inst2 twistNameBody o (nameModelData q d s a b j u) ≐
      charName (q*d) (entry (table q d) o) s a b j u := by
  obtain ⟨eq,ed,es,ea,eb,ej,eu⟩ := projections (Γ := Γ) q d s a b j u
  have read := (show Γ ⊢[PRAAx] _ by
    ipra_congr (charName (var 0*var 1) (entry (table (var 0) (var 1)) (var 7)) (var 2) (var 3) (var 4) (var 5)
        (var 6) : PTm 8)
      with [eq,ed,es,ea,eb,ej,eu,.eqRefl o]
      using [subst_charName,subst_entry,PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul])
  simpa only [twistNameBody,inst2,subst_charName,subst_entry,PrimeRemainderRealMeanRows.subst_table,PTm.subst_mul,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] using read

theorem name_model_at (o q d s a b j u : PTm n) :
    Γ ⊢[PRAAx] inst2 nameModelBody o (nameModelData q d s a b j u) ≐
      qsub (charName q o s a b j u) (charName (q*d) (entry (table q d) o) s a b j u) := by
  have h := qsub_congr (own_name_at (Γ := Γ) o q d s a b j u) (twist_name_at (Γ := Γ) o q d s a b j u)
  simpa only [nameModelBody,inst2,subst_qsub] using h

/-! ### The model and its split -/

/-- The model of the paired columns on the names: the paired nonprincipal names plus the principal
value `P` paired with the name of the twist of the principal character. -/
def twistedNameModel (q d s a b j u P : PTm n) : PTm n :=
  qadd (sum nameModelBody (count q) (nameModelData q d s a b j u))
    (qsub P (charName (q*d) (entry (table q d) (count q)) s a b j u))

/-- `Σ_{o < count q} charName q o s a b j u` (the twist `d` is not read). -/
def characterNames (q d s a b j u : PTm n) : PTm n :=
  sum ownNameBody (count q) (nameModelData q d s a b j u)

/-- `Σ_{o ≤ count q} charName (q·d) e_o s a b j u`, the names of the `count q + 1` twisted characters. -/
def twistedNames (q d s a b j u : PTm n) : PTm n :=
  sum twistNameBody (succ (count q)) (nameModelData q d s a b j u)

private theorem regroup (A P B L : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub A B) (qsub P L) ≐ qsub (qadd A P) (qadd B L) :=
  Prf.eqSymm (GaussianNameArithmetic.sum_difference A B P L)

/-- **Regrouping.** The name model is the untwisted names plus `P` minus the twisted names. -/
theorem name_model_split (q d s a b j u P : PTm n) :
    Γ ⊢[PRAAx] twistedNameModel q d s a b j u P ≐
      qsub (qadd (characterNames q d s a b j u) P) (twistedNames q d s a b j u) := by
  let y := nameModelData q d s a b j u
  let C0 := count q
  let So := sum ownNameBody C0 y
  let St := sum twistNameBody C0 y
  exact (qadd_congr
      ((GaussianRationalFiniteSum.sum_add ownNameBody (negativeBody twistNameBody) C0 y).eqTrans
        (qadd_congr (.eqRefl So) (sum_negative twistNameBody C0 y)))
      (.eqRefl _)).eqTrans
    ((regroup So P St (charName (q*d) (entry (table q d) C0) s a b j u)).eqTrans
      (qsub_congr (.eqRefl _)
        ((GaussianRationalFiniteSum.sum_succ twistNameBody C0 y).eqTrans
          (qadd_congr (.eqRefl St) (twist_name_at C0 q d s a b j u))).eqSymm))

/-! ### The paired columns and the residue sum -/

/-- **The paired columns against the names, for every `b < a`.** -/
theorem signed_against_name_model (r q d a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let s := nameClock r b
    Γ ⊢[PRAAx] distanceBounded
      (columnFirst (matrix weightBody) X (succ (count q)) (parameters q d (characterClock p) (weightData p K p a b j (b*H) b)))
      (twistedNameModel q d s a b j (b*H) (eulerPrefix q p K p a b j (b*H) b X zero))
      (columnError q) (unit r) := by
  intro p K X s
  let c := characterClock p
  let P := parameters q d c (weightData p K p a b j (b*H) b)
  let M := matrix weightBody
  let f := columnSumBody M
  let y := nameModelData q d s a b j (b*H)
  let E := eulerPrefix q p K p a b j (b*H) b X zero
  let C0 := count q
  have hU : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  have hqd : Γ ⊢[PRAAx] le one (q*d) :=
    positive_product _ _ hq (le_trans Common.one_le_two (LeanProofs.IPRA.AnalyticNumberTheory.Mobius.prime_two hd))
  -- the nonprincipal columns
  have heads : Γ ⊢[PRAAx] distanceBounded (sum f C0 (pairT X P)) (sum nameModelBody C0 y) (C0*(num 3+num 3)) (unit r) := by
    refine sum_distance_of_counterexample f nameModelBody C0 (pairT X P) y (num 3+num 3) (unit r) hU ?_
    let w := counterexample f nameModelBody C0 (pairT X P) y (num 3+num 3) (unit r)
    let Δ := lt w C0 :: Γ
    have hw : Δ ⊢[PRAAx] lt w C0 := Prf.hyp0
    exact distance_congr ((column_sum_at M w X P).eqTrans
        (PrimeRemainderComplexFiniteEuler.retained_column_readback q d c p K p a b j (b*H) b X w hw)).eqSymm
      (name_model_at w q d s a b j (b*H)).eqSymm (.eqRefl _) (.eqRefl _) (distance_difference_same _ _ _ _ _ _ _ hU.wk
        (euler_head_against_name r q w a b H j hq.wk hw hb.wk ha.wk)
        (euler_head_against_name r (q*d) (entry (table q d) w) a b H j hqd.wk
          (twist_table_live q d w hq.wk hd.wk ho.wk hc.wk (le_trans hw (le_succ_self _))).andE₁
          hb.wk ha.wk))
  -- the principal column
  have last : Γ ⊢[PRAAx] distanceBounded (inst2 f C0 (pairT X P))
      (qsub E (charName (q*d) (entry (table q d) (count q)) s a b j (b*H))) (zero+num 3) (unit r) :=
    distance_congr ((column_sum_at M C0 X P).eqTrans
        (PrimeRemainderComplexFiniteEuler.principal_column_readback q d c p K p a b j (b*H) b X)).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_difference_same _ _ _ _ _ _ _ hU (distance_refl_zero E (unit r) hU)
        (euler_head_against_name r (q*d) (entry (table q d) (count q)) a b H j hqd
          (twist_table_live q d (count q) hq hd ho hc (le_refl _)).andE₁ hb ha))
  exact distance_congr (GaussianRationalFiniteSum.sum_succ f C0 (pairT X P)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU heads last)

/-- **The twisted class sum against the names, for every `b < a`.** -/
theorem residue_against_name_model (r q d a b H j s' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (htw : Γ ⊢[PRAAx] le (twistPhaseClock d s') (headPrecision r b))
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q s') (headPrecision r b)) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let s := nameClock r b
    Γ ⊢[PRAAx] distanceBounded
      (sum (MellinTwistCoefficient.residueBody weightBody) X (parameters q d (characterClock p) (weightData p K p a b j (b*H) b)))
      (twistedNameModel q d s a b j (b*H) (eulerPrefix q p K p a b j (b*H) b X zero))
      (signedError q X*unit r+columnError q*unit s') (unit s'*unit r) := by
  intro p K X s
  let c := characterClock p
  exact MellinBridgeClassSum.triangle (unit_positive s') (unit_positive r)
    (residue_against_signed q d c p K p a b j (b*H) b X s' (binaryLength X) hq hd ho hc hb
      (binary_length_correct X).andE₁ (le_trans htw (le_trans (le_add_right _ _) (le_add_left _ _)))
      (le_trans (add_le_add_right _ hrel) (le_add_left _ _)))
    (distance_congr (character_first_eq weightBody q d c X (weightData p K p a b j (b*H) b)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (signed_against_name_model r q d a b H j hq hd ho hc hb ha))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightNames
