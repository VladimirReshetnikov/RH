import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnReindex

/-! Exact transport of both lifted root samples to the common product
order, followed by the checked error for a reduced sum of exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistSampleProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open CharacterRootObservation (rootSample subst_rootSample rootSample_canonical)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelPrimeIdentity (root_at_zero)
open ChangedLevelUnitProducts (unit_project)
open ChangedLevelExponentPacket (liftRaw subst_liftRaw changedRaw)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelExponentPacketValidity (sourceDigit_read changedRaw_digit_unit digitMul_units)
open GeneratedExponentTables (block block_entry rawAt count indexOfRaw)
open RawExponentTableProgram (totientT rawDigit rawTable subst_rawDigit subst_rawTable subst_totientT)
open RawCharacterVerifier (nonzeroT digitMulT)
open RetainedCharacterDigitProduct (successor_bit digit_product_congr)
open RetainedCharacterCycle (packet_support)
open RetainedCharacterPrincipalCode (principalRaw principal_digit)
open RetainedCharacterRawProduct (rawProduct raw_product_digit)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_principal augmented_retained)
open RetainedCharacterColumnReindex (augmentedSample subst_augmentedSample
  augmented_sample_principal augmented_sample_retained)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live)
open PrimeRemainderTwistOrdinal (twistRaw table)
open PrimeRemainderTwistValidity (twist_table_live principal_lift)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev digit (q A r : PTm n) : PTm n := rawDigit A (totientT q) r
private abbrev exponent (q A r : PTm n) : PTm n := monus (digit q A r) one

private def lifted (q Q A : PTm n) : PTm n := liftRaw (rawTable A q (totientT q)) q Q

ipra_subst lifted [subst_liftRaw,subst_rawTable,subst_totientT]

private theorem root_congr {p h h' e e' : PTm n}
    (hh : Γ ⊢[PRAAx] h ≐ h') (he : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] rootSample p h e ≐ rootSample p h' e' := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,hh,he] using [subst_rootSample]

private theorem digit_congr (q : PTm n) {A A' r r' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hr : Γ ⊢[PRAAx] r ≐ r') :
    Γ ⊢[PRAAx] digit q A r ≐ digit q A' r' := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [hA,.eqRefl (totientT q),hr] using [subst_rawDigit]

private theorem lifted_congr (q Q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] lifted q Q A ≐ lifted q Q B := by
  ipra_congr (lifted (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q,.eqRefl Q,h] using [subst_lifted]

private theorem exponent_bound (q A r : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] lt (exponent q A r) (totientT q) := by
  let h := totientT q
  have hpos := Order.phi_pos hq
  have hd : Γ ⊢[PRAAx] lt (digit q A r) (succ h) := rem_lt' (Common.pos_of_succ (.eqRefl (succ h))) _
  have cut := LeanProofs.IPRA.Order.monus_le_of_le_add
    (le_congr (.eqRefl _) ((hpos.eqTrans (succ_eq_add_one _)).eqTrans (add_comm _ _))
      (LeanProofs.IPRA.Order.le_of_lt_succ hd))
  exact lt_congr (.eqRefl _) hpos.eqSymm (LeanProofs.IPRA.Order.lt_succ_of_le cut)

theorem sample_at_raw (q a p t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hu : Γ ⊢[PRAAx] gcd t q ≐ one) :
    Γ ⊢[PRAAx] sample q a p t ≐ rootSample p (totientT q) (exponent q (rawAt q a) (rem t q)) := by
  let r := rem t q
  let T := entry (block q) a
  let t₀ := entry (sndT T) r
  let z := rootSample p (fstT T) (monus t₀ one)
  have hr := rem_lt' hq t
  have support : Γ ⊢[PRAAx] nonzeroT t₀ ≐ one :=
    (packet_support q a r ha hr).eqTrans (eqb_of_eq ((gcd_rem hq t).eqTrans hu))
  have mask : Γ ⊢[PRAAx] naturalPoint (nonzeroT t₀) ≐ naturalPoint one := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [support] using [subst_naturalPoint]
  have source : Γ ⊢[PRAAx] sample q a p t ≐ z :=
    (qmul_congr mask (.eqRefl z)).eqTrans
      ((qmul_commutative qone z).eqTrans (qmul_one_right z (rootSample_canonical _ _ _)))
  have order : Γ ⊢[PRAAx] fstT T ≐ totientT q :=
    (congrFst (block_entry q a ha)).eqTrans (fst_pair _ _)
  exact source.eqTrans (root_congr order (congrMonus (sourceDigit_read q a r ha hr) (.eqRefl _)))

private theorem restore_residue (q Q t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) : Γ ⊢[PRAAx] rem (rem t Q) q ≐ rem t q :=
  Division.rem_rem_of_mul hq hQ (eq_of_dvd' hq hdiv)

private theorem lifted_retained (q Q a p t A : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hA : Γ ⊢[PRAAx] A ≐ rawAt q a) (hu : Γ ⊢[PRAAx] gcd t Q ≐ one) :
    let r := rem t Q
    let B := lifted q Q A
    Γ ⊢[PRAAx] (nonzeroT (digit Q B r) ≐ one) ⋏
      (rootSample p (totientT Q) (exponent Q B r) ≐ sample q a p t) := by
  intro r B
  let h := totientT q
  let H := totientT Q
  let m := quo H h
  let e := exponent q (rawAt q a) (rem t q)
  have src : Γ ⊢[PRAAx] sndT (entry (block q) a) ≐ rawTable (rawAt q a) q h :=
    (congrSnd (block_entry q a ha)).eqTrans (snd_pair _ _)
  have Bcode : Γ ⊢[PRAAx] B ≐ changedRaw q Q a := by
    refine (lifted_congr q Q hA).eqTrans ?_
    change Γ ⊢[PRAAx] liftRaw (rawTable (rawAt q a) q h) q Q ≐ liftRaw (sndT (entry (block q) a)) q Q
    ipra_congr (liftRaw (var 0) (var 1) (var 2) : PTm 3)
      with [src.eqSymm,.eqRefl q,.eqRefl Q] using [subst_liftRaw]
  have rUnit := (gcd_rem hQ t).eqTrans hu
  have targetDigit : Γ ⊢[PRAAx] digit Q B r ≐ succ (e*m) :=
    (digit_congr Q Bcode (.eqRefl r)).eqTrans
      ((changedRaw_digit_unit hq hQ hdiv ha r (rem_lt' hQ t) (eqb_of_eq rUnit)).eqTrans
        (congrSucc (congrMul (congrMonus
          (digit_congr q (.eqRefl _) (restore_residue q Q t hq hQ hdiv)) (.eqRefl _)) (.eqRefl _))))
  have ord := totient_scale q Q hq hQ hdiv
  have srcUnit : Γ ⊢[PRAAx] gcd t q ≐ one :=
    (gcd_rem hq t).eqSymm.eqTrans (unit_project hq hdiv hu)
  have sourceRead := sample_at_raw q a p t hq ha srcUnit
  have ex : Γ ⊢[PRAAx] exponent Q B r ≐ m*e :=
    (congrMonus targetDigit (.eqRefl one)).eqTrans
      ((succ_monus_succ _ _).eqTrans ((monus_zero _).eqTrans (mul_comm _ _)))
  have equalPhase : Γ ⊢[PRAAx] rootSample p H (exponent Q B r) ≐ rootSample p h e :=
    (root_congr (ord.andE₂.eqTrans (mul_comm h m)) ex).eqTrans
      (rootSample_scale_order p h e m (Common.one_le_of_pos (Order.phi_pos hq)) ord.andE₁)
  exact .andI (successor_bit targetDigit) (equalPhase.eqTrans sourceRead.eqSymm)

private theorem lifted_augmented (q Q a p t : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (ha : Γ ⊢[PRAAx] lt a (succ (count q)))
    (hu : Γ ⊢[PRAAx] gcd t Q ≐ one) :
    let r := rem t Q
    let B := lifted q Q (augmentedRaw q a)
    Γ ⊢[PRAAx] (nonzeroT (digit Q B r) ≐ one) ⋏
      (rootSample p (totientT Q) (exponent Q B r) ≐ augmentedSample q p t a) := by
  intro r B
  refine (LeanProofs.IPRA.Order.lt_succ_cases ha).orE ?_ ?_
  · have read := lifted_retained q Q a p t (augmentedRaw q a) hq.wk hQ.wk hdiv.wk Prf.hyp0
      (augmented_retained q a Prf.hyp0) hu.wk
    exact .andI read.andE₁ (read.andE₂.eqTrans (augmented_sample_retained q p t a Prf.hyp0).eqSymm)
  · let Δ := (a ≐ count q)::Γ
    have ha' : Δ ⊢[PRAAx] a ≐ count q := Prf.hyp0
    have Bcode : Δ ⊢[PRAAx] B ≐ principalRaw Q :=
      (lifted_congr q Q (augmented_principal q a ha')).eqTrans (principal_lift q Q hq.wk hQ.wk hdiv.wk)
    have rUnit : Δ ⊢[PRAAx] gcd r Q ≐ one := (gcd_rem hQ.wk t).eqTrans hu.wk
    have targetDigit : Δ ⊢[PRAAx] digit Q B r ≐ one :=
      (digit_congr Q Bcode (.eqRefl r)).eqTrans
        ((principal_digit Q r hQ.wk (rem_lt' hQ.wk t)).eqTrans (eqb_of_eq rUnit))
    have read : Δ ⊢[PRAAx] augmentedSample q p t a ≐ augmentedSample q p t (count q) := by
      ipra_congr (augmentedSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q,.eqRefl p,.eqRefl t,ha'] using [subst_augmentedSample]
    have mask : Δ ⊢[PRAAx] eqb (gcd t q) one ≐ one :=
      eqb_of_eq ((gcd_rem hq.wk t).eqSymm.eqTrans (unit_project hq.wk hdiv.wk hu.wk))
    have point : Δ ⊢[PRAAx] naturalPoint (eqb (gcd t q) one) ≐ naturalPoint one := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [mask] using [subst_naturalPoint]
    have source := read.eqTrans ((augmented_sample_principal q p t).eqTrans point)
    have target := (root_congr (.eqRefl (totientT Q))
      ((congrMonus targetDigit (.eqRefl _)).eqTrans (monus_self one))).eqTrans
      (root_at_zero p (totientT Q) (Common.one_le_of_pos (Order.phi_pos hQ.wk)))
    exact .andI (successor_bit targetDigit) (target.eqTrans source.eqSymm)

/-- The numerical sample at the actual product-table ordinal is within
the cyclic multiplication error of the ordinary level-q sample times
the sampled Legendre character at level d. -/
theorem twist_sample_product (q d a p t s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (ha : Γ ⊢[PRAAx] lt a (succ (count q)))
    (hu : Γ ⊢[PRAAx] gcd t (q*d) ≐ one)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    let Q := q*d
    let j := entry (table q d) a
    let b := indexOfRaw d (legendreRaw d)
    Γ ⊢[PRAAx] distanceBounded (qmul (augmentedSample q p t a) (sample d b p t))
      (sample Q j p t) cyclicProductBudget (pw two s) := by
  intro Q j b
  let r := rem t Q
  let H := totientT Q
  let A := lifted q Q (augmentedRaw q a)
  let B := lifted d Q (legendreRaw d)
  let x := exponent Q A r
  let y := exponent Q B r
  have qpos := Common.pos_of_one_le hq
  have dpos := Common.pos_of_two_le (prime_two hd)
  have hQ2 : Γ ⊢[PRAAx] le two Q := le_congr (one_mul two) (.eqRefl _) (Common.mul_le_mul hq (prime_two hd))
  have hQ := Common.pos_of_two_le hQ2
  have hH := Common.one_le_of_pos (Order.phi_pos hQ)
  have qDiv : Γ ⊢[PRAAx] dvd q Q := DiophantineNumberTheory.Coprime.dvd_mul' qpos d (DiophantineNumberTheory.Coprime.dvd_self' qpos)
  have dDiv : Γ ⊢[PRAAx] dvd d Q := dvd_congr (mul_comm d q) (DiophantineNumberTheory.Coprime.dvd_mul' dpos q (DiophantineNumberTheory.Coprime.dvd_self' dpos))
  have left := lifted_augmented q Q a p t qpos hQ qDiv ha hu
  have leg := legendre_index_live d hd ho
  have right := lifted_retained d Q b p t (legendreRaw d) dpos hQ dDiv leg.andE₁ leg.andE₂.eqSymm hu
  have row := twist_table_live q d a hq hd ho hc ha
  have D : Γ ⊢[PRAAx] digit Q (rawAt Q j) r ≐ digitMulT H (digit Q A r) (digit Q B r) :=
    (digit_congr Q row.andE₂ (.eqRefl r)).eqTrans (raw_product_digit Q A B r hQ (rem_lt' hQ t))
  have P : Γ ⊢[PRAAx] exponent Q (rawAt Q j) r ≐ rem (x+y) H :=
    (congrMonus (D.eqTrans (digitMul_units H _ _ left.andE₁ right.andE₁)) (.eqRefl one)).eqTrans
      ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have sampled := (sample_at_raw Q j p t hQ row.andE₁ hu).eqTrans (root_congr (.eqRefl H) P)
  exact distance_congr (qmul_congr left.andE₂ right.andE₂) sampled.eqSymm (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p H x y s hH (exponent_bound Q A r hQ) (exponent_bound Q B r hQ) hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistSampleProduct
