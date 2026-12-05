import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistSampleProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistColumnGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerWeightReadback
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelSampleProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterHalfTurnReadback

/-! Compare the original finite Legendre root sample to its literal
positive and negative quadratic bits. The resulting product keeps the
ordinary character at its original level even at a ramified integer. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendreSampleReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem cop_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.GoldbachPhi (phi_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qsub_congr qzero_add qmul_zero_left qmul_zero_right)
open GaussianRationalMetric (qsub qnegative qnegative_canonical distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_triangle_same distance_symmetric)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono_one)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterHalfTurnReadback (halfTurnClock half_turn_near_negative_one)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeIdentity (root_at_zero)
open GeneratedExponentTables (rawAt count indexOfRaw)
open RawExponentTableProgram (totientT rawDigit subst_rawDigit)
open RetainedCharacterColumn (sample_at_nonunit)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample
  augmented_sample_principal augmented_sample_retained)
open PrimeRemainderLegendrePacket (legendreRaw legendreDigit raw_digit_at)
open PrimeRemainderLegendreValidity (legendre_index_live)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderTwistValidity (twist_table_live)
open PrimeRemainderTwistSampleProduct (sample_at_raw twist_sample_product)
open PrimeRemainderTwistColumnGuards (quadratic_columns_at_product_residue)
open PrimeRemainderEulerWeightReadback (natural_congr natural_zero)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev plus (d t : PTm n) := inst2 quadP t d
private abbrev minus (d t : PTm n) := inst2 quadM t d

/-- The two arithmetic sign bits used by the original progression. -/
def signedQuadraticValue (d t : PTm n) : PTm n :=
  qsub (naturalPoint (plus d t)) (naturalPoint (minus d t))

private theorem plus_minus_at_residue (d t : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] (plus d (rem t d) ≐ plus d t) ⋏ (minus d (rem t d) ≐ minus d t) := by
  have e : Γ ⊢[PRAAx] rem t (one*d) ≐ rem t d := congrAp2 remF (.eqRefl t) (one_mul d)
  have rows := quadratic_columns_at_product_residue t one d (le_refl one) hd
  exact .andI ((congrInst2 quadP e.eqSymm (.eqRefl _)).eqTrans rows.andE₂.andE₁)
    ((congrInst2 quadM e.eqSymm (.eqRefl _)).eqTrans rows.andE₂.andE₂)

private theorem value_nonunit (d t : PTm n) (hu : Γ ⊢[PRAAx] neg (gcd t d ≐ one)) :
    Γ ⊢[PRAAx] signedQuadraticValue d t ≐ qzero := by
  have sum := (qc_quad_split t d).eqTrans (eqb_of_ne hu)
  have p := le_congr (.eqRefl _) sum (le_add_right (plus d t) (minus d t))
  have m := le_congr (.eqRefl _) sum (le_add_left (minus d t) (plus d t))
  have R (x : PTm n) (h : Γ ⊢[PRAAx] le x zero) : Γ ⊢[PRAAx] naturalPoint x ≐ qzero :=
    (natural_congr ((monus_zero x).eqSymm.eqTrans h)).eqTrans natural_zero
  exact (qsub_congr (R _ p) (R _ m)).eqTrans (GaussianCoefficientNormOrder.qsub_self _)

private theorem unit_bits (d t : PTm n) (hu : Γ ⊢[PRAAx] gcd t d ≐ one) :
    Γ ⊢[PRAAx] ((plus d t ≐ one) ⋏ (minus d t ≐ zero)) ⋎
      ((plus d t ≐ zero) ⋏ (minus d t ≐ one)) := by
  let P := plus d t
  let M := minus d t
  have sum := (qc_quad_split t d).eqTrans (eqb_of_eq hu)
  refine (lt_or_le zero P).orE ?_ ?_
  · let Δ := lt zero P :: Γ
    have p : Δ ⊢[PRAAx] P ≐ one :=
      le_antisymm (le_congr (.eqRefl _) sum.wk (le_add_right P M)) Prf.hyp0
    have m := add_left_cancel ((congrAdd p.eqSymm (.eqRefl M)).eqTrans (sum.wk.eqTrans (add_zero one).eqSymm))
    exact .orI₁ (.andI p m)
  · let Δ := le P zero :: Γ
    have p : Δ ⊢[PRAAx] P ≐ zero := (monus_zero P).eqSymm.eqTrans Prf.hyp0
    have m := (zero_add M).eqSymm.eqTrans ((congrAdd p.eqSymm (.eqRefl M)).eqTrans sum.wk)
    exact .orI₂ (.andI p m)

private theorem read_plus (d t : PTm n)
    (h : Γ ⊢[PRAAx] (plus d t ≐ one) ⋏ (minus d t ≐ zero)) :
    Γ ⊢[PRAAx] signedQuadraticValue d t ≐ qone :=
  (qsub_congr (natural_congr h.andE₁) ((natural_congr h.andE₂).eqTrans natural_zero)).eqTrans
    (GaussianRationalReconstruction.qsub_zero_right qone qone_canonical)

private theorem read_minus (d t : PTm n)
    (h : Γ ⊢[PRAAx] (plus d t ≐ zero) ⋏ (minus d t ≐ one)) :
    Γ ⊢[PRAAx] signedQuadraticValue d t ≐ qnegative qone :=
  (qsub_congr ((natural_congr h.andE₁).eqTrans natural_zero) (natural_congr h.andE₂)).eqTrans
    (qzero_add _ (qnegative_canonical _))

private theorem exponent_congr (p H : PTm n) {e f : PTm n} (h : Γ ⊢[PRAAx] e ≐ f) :
    Γ ⊢[PRAAx] rootSample p H e ≐ rootSample p H f := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl H,h] using [subst_rootSample]

private theorem half_totient (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] quo (totientT d) two+quo (totientT d) two ≐ totientT d := by
  have even : Γ ⊢[PRAAx] totientT d ≐ two*half d :=
    add_right_cancel ((phi_prime hp).eqTrans (odd_of ho))
  have quot : Γ ⊢[PRAAx] quo (totientT d) two ≐ half d := Division.quo_eq_mul (.eqRefl two) even
  exact (congrAdd quot quot).eqTrans ((by ipra_ring : Γ ⊢[PRAAx] half d+half d ≐ two*half d).eqTrans even.eqSymm)

/-- A single literal Legendre observation agrees with the actual signed
quadratic coefficient to dyadic precision, including the ramified rows. -/
theorem sampled_legendre_sign (d t p s : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hp : Γ ⊢[PRAAx] le (halfTurnClock (totientT d) s) p) :
    Γ ⊢[PRAAx] distanceBounded (sample d (indexOfRaw d (legendreRaw d)) p t)
      (signedQuadraticValue d t) one (pw two s) := by
  let j := indexOfRaw d (legendreRaw d)
  let r := rem t d
  let H := totientT d
  let e := quo H two
  let E := pw two s
  let W := signedQuadraticValue d t
  have dPos := Common.pos_of_two_le (prime_two hd)
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_of_pos (Order.phi_pos dPos)
  have hE : Γ ⊢[PRAAx] le one E := unit_positive s
  have bitsRead := plus_minus_at_residue d t (le_trans Common.one_le_two (prime_two hd))
  have live := legendre_index_live d hd ho
  have dig : Γ ⊢[PRAAx] rawDigit (rawAt d j) H r ≐ legendreDigit d r := by
    refine (Prf.eqTrans ?_ (raw_digit_at d r dPos (rem_lt' dPos t)))
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [live.andE₂,.eqRefl H,.eqRefl r] using [subst_rawDigit]
  refine (eq_or_ne (gcd t d) one).orE ?_ ?_
  · let Δ := (gcd t d ≐ one)::Γ
    have root : Δ ⊢[PRAAx] sample d j p t ≐ rootSample p H (monus (legendreDigit d r) one) :=
      (sample_at_raw d j p t dPos.wk live.andE₁.wk Prf.hyp0).eqTrans
        (exponent_congr p H (congrMonus dig.wk (.eqRefl one)))
    refine (unit_bits d t (Prf.hyp0 : Δ ⊢[PRAAx] gcd t d ≐ one)).orE ?_ ?_
    · let Z := ((plus d t ≐ one) ⋏ (minus d t ≐ zero))::Δ
      have on : Z ⊢[PRAAx] (plus d t ≐ one) ⋏ (minus d t ≐ zero) := Prf.hyp0
      have p' := bitsRead.andE₁.wk.wk.eqTrans on.andE₁
      have m' := bitsRead.andE₂.wk.wk.eqTrans on.andE₂
      have digit : Z ⊢[PRAAx] legendreDigit d r ≐ one :=
        (congrAdd p' (congrMul (.eqRefl _) m')).eqTrans (by ipra_ring)
      have read := root.wk.eqTrans ((exponent_congr p H ((congrMonus digit (.eqRefl _)).eqTrans (monus_self one))).eqTrans
        (root_at_zero p H hH.wk.wk))
      exact distance_radius_mono_same hE.wk.wk (zero_le _)
        (distance_congr read.eqSymm (read_plus d t on).eqSymm (.eqRefl _) (.eqRefl _)
          (distance_refl_zero qone E hE.wk.wk))
    · let Z := ((plus d t ≐ zero) ⋏ (minus d t ≐ one))::Δ
      have on : Z ⊢[PRAAx] (plus d t ≐ zero) ⋏ (minus d t ≐ one) := Prf.hyp0
      have p' := bitsRead.andE₁.wk.wk.eqTrans on.andE₁
      have m' := bitsRead.andE₂.wk.wk.eqTrans on.andE₂
      have digit : Z ⊢[PRAAx] legendreDigit d r ≐ succ e :=
        (congrAdd p' (congrMul (.eqRefl _) m')).eqTrans (by ipra_ring)
      have read := root.wk.eqTrans (exponent_congr p H ((congrMonus digit (.eqRefl _)).eqTrans
        ((succ_monus_succ _ _).eqTrans (monus_zero _))))
      have hHalf : Z ⊢[PRAAx] e+e ≐ H := half_totient d hd.wk.wk ho.wk.wk
      have hpos : Z ⊢[PRAAx] le one e := by
        refine (zero_or_succ e).orE ?_ (Common.one_le_of_pos Prf.hyp0)
        have hz : (e ≐ zero)::Z ⊢[PRAAx] H ≐ zero :=
          hHalf.wk.eqSymm.eqTrans ((congrAdd Prf.hyp0 Prf.hyp0).eqTrans (zero_add zero))
        exact lt_zero_absurd _ (le_congr (.eqRefl _) hz hH.wk.wk.wk)
      have hlt : Z ⊢[PRAAx] lt e H := le_congr (succ_eq_add_one e).eqSymm hHalf (add_le_add_left e hpos)
      exact distance_congr read.eqSymm (read_minus d t on).eqSymm (.eqRefl _) (.eqRefl _)
        (half_turn_near_negative_one p H e s hH.wk.wk hpos hlt hHalf hp.wk.wk)
  · let Δ := neg (gcd t d ≐ one)::Γ
    exact distance_radius_mono_same hE.wk (zero_le _)
      (distance_congr (sample_at_nonunit d j p t dPos.wk live.andE₁.wk Prf.hyp0).eqSymm
        (value_nonunit d t (Prf.hyp0 : Δ ⊢[PRAAx] neg (gcd t d ≐ one))).eqSymm
        (.eqRefl _) (.eqRefl _) (distance_refl_zero qzero E hE.wk))

private theorem augmented_at_principal (q p t a : PTm n) (ha : Γ ⊢[PRAAx] a ≐ count q) :
    Γ ⊢[PRAAx] augmentedSample q p t a ≐ naturalPoint (eqb (gcd t q) one) := by
  have read : Γ ⊢[PRAAx] augmentedSample q p t a ≐ augmentedSample q p t (count q) := by
    ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl p,.eqRefl t,ha] using [subst_augmentedSample]
  exact read.eqTrans (augmented_sample_principal q p t)

private theorem augmented_bound (q p t a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) :
    Γ ⊢[PRAAx] bounded (augmentedSample q p t a) (pw (num 3) (num 8)) one := by
  refine (LeanProofs.IPRA.Order.lt_succ_cases ha).orE ?_ ?_
  · exact GaussianRationalReciprocal.bound_congr
      (augmented_sample_retained q p t a Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (ChangedLevelSampleProduct.sample_radius q a p t (Common.pos_of_one_le hq.wk) Prf.hyp0)
  · have e := augmented_at_principal q p t a (Prf.hyp0 : (a ≐ count q)::Γ ⊢[PRAAx] a ≐ count q)
    have b := CharacterPiRadius.natural_point_bounded (Γ := (a ≐ count q)::Γ) (eqb (gcd t q) one)
    exact GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_trans (Common.eqb_le_one _ _) (pw_one_le (Common.one_le_succ two) (num 8))) b)

private theorem augmented_nonunit (q p t a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q))) (hu : Γ ⊢[PRAAx] neg (gcd t q ≐ one)) :
    Γ ⊢[PRAAx] augmentedSample q p t a ≐ qzero := by
  refine (LeanProofs.IPRA.Order.lt_succ_cases ha).orE ?_ ?_
  · exact (augmented_sample_retained q p t a Prf.hyp0).eqTrans
      (sample_at_nonunit q a p t (Common.pos_of_one_le hq.wk) Prf.hyp0 hu.wk)
  · exact (augmented_at_principal q p t a Prf.hyp0).eqTrans
      ((natural_congr (eqb_of_ne hu.wk)).eqTrans natural_zero)

/-- Pay both the common-order phase product and the actual half turn. -/
def twistPhaseClock (d s : PTm n) : PTm n :=
  phasePrecisionFloor s+halfTurnClock (totientT d) s

/-- The actual twisted ordinal approximates multiplication by the
literal signed quadratic value. The result covers nonunits of either
factor, with the original untwisted sample still at q. -/
theorem twist_sample_signed (q d a p t s : PTm n)
    (ht : Γ ⊢[PRAAx] le one t)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q)))
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) p) :
    let Q := q*d
    let j := entry (table q d) a
    Γ ⊢[PRAAx] distanceBounded (qmul (augmentedSample q p t a) (signedQuadraticValue d t))
      (sample Q j p t) (pw (num 3) (num 8)+cyclicProductBudget) (pw two s) := by
  intro Q j
  let D := pw two s
  let C : PTm n := pw (num 3) (num 8)
  let A := augmentedSample q p t a
  let W := signedQuadraticValue d t
  let B := sample d (indexOfRaw d (legendreRaw d)) p t
  have hD : Γ ⊢[PRAAx] le one D := unit_positive s
  have hbasic : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p := le_trans (le_add_right _ _) hp
  have hleg : Γ ⊢[PRAAx] le (halfTurnClock (totientT d) s) p := le_trans (le_add_left _ _) hp
  refine (eq_or_ne (gcd t Q) one).orE ?_ ?_
  · let Δ := (gcd t Q ≐ one)::Γ
    have live : Δ ⊢[PRAAx] gcd t Q ≐ one := Prf.hyp0
    have scalar := sampled_legendre_sign (Γ := Δ) d t p s hd.wk ho.wk hleg.wk
    have prod := twist_sample_product q d a p t s hq.wk hd.wk ho.wk hc.wk ha.wk live hbasic.wk
    have close : Δ ⊢[PRAAx] distanceBounded (qmul A W) (qmul A B) C D :=
      distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
        (distance_mul_left_one hD.wk (augmented_bound q p t a hq.wk ha.wk)
          (distance_symmetric B W one D hD.wk scalar))
    exact distance_triangle_same _ _ _ _ _ _ hD.wk close prod
  · let Δ := neg (gcd t Q ≐ one)::Γ
    have dead : Δ ⊢[PRAAx] neg (gcd t Q ≐ one) := Prf.hyp0
    have left : Δ ⊢[PRAAx] qmul A W ≐ qzero := by
      refine (eq_or_ne (gcd t q) one).orE ?_ ?_
      · have v : (gcd t q ≐ one)::Δ ⊢[PRAAx] neg (gcd t d ≐ one) :=
          .impI (.impE dead.wk.wk (coprime_mul (Common.pos_of_one_le ht.wk.wk.wk) Prf.hyp1 Prf.hyp0))
        exact (qmul_congr (.eqRefl A) (value_nonunit d t v)).eqTrans (qmul_zero_right _)
      · exact (qmul_congr (augmented_nonunit q p t a hq.wk.wk ha.wk.wk Prf.hyp0) (.eqRefl W)).eqTrans
          (qmul_zero_left _)
    have hQ : Δ ⊢[PRAAx] le one Q := GaussianRationalHorner.positive_product _ _ hq.wk
      (le_trans Common.one_le_two (prime_two hd.wk))
    have jLive := (twist_table_live (Γ := Δ) q d a hq.wk hd.wk ho.wk hc.wk ha.wk).andE₁
    have right := sample_at_nonunit Q j p t (Common.pos_of_one_le hQ) jLive dead
    exact distance_radius_mono_same hD.wk (zero_le _)
      (distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) (distance_refl_zero qzero D hD.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendreSampleReadback
