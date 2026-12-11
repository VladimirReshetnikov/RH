import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelRawProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelReflexivity
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistValidity
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! The augmented final row is the actual Legendre packet induced to
the product modulus. At base modulus one it is the literal Legendre
ordinal and is the only row in the original twisted table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalTwistOrdinal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ChangedLevelExponentPacket (liftRaw changedRaw changedIndex subst_liftRaw)
open ChangedLevelExponentPacketBounds (changedRaw_bounded)
open ChangedLevelExponentPacketValidity (changedRaw_identity changedRaw_support changedRaw_product digitMul_units subst_changedIndex)
open ChangedLevelRawProduct (liftCode subst_liftCode)
open ChangedLevelReflexivity (changed_index_self)
open GeneratedExponentTables (block block_entry count indexOfRaw rawAt)
open PrimeRemainderLegendrePacket (legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live)
open PrimeRemainderTwistOrdinal (twistIndex twistRaw table table_entry)
open PrimeRemainderTwistValidity (principal_lift)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_principal)
open RetainedCharacterDigitProduct (successor_bit zero_bit zero_of_zero_bit digit_product_zero_left)
open RetainedCharacterPrincipalCode (principalRaw principal_digit subst_principalRaw)
open RetainedCharacterRawExtensionality (raw_ext)
open RetainedCharacterRawProduct (laws rawProduct raw_product_digit raw_product_bound support_at subst_laws subst_rawProduct)
open RawCharacterVerifier (digitMulT)
open RawExponentTableProgram (rawBound rawDigit rawTable totientT subst_totientT subst_rawTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem principal_row (Q A r : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (valid : Γ ⊢[PRAAx] laws Q A)
    (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] rawDigit (rawProduct Q (principalRaw Q) A) (totientT Q) r ≐ rawDigit A (totientT Q) r := by
  let H := totientT Q
  let a := rawDigit (principalRaw Q) H r
  let e := rawDigit A H r
  have pRead := principal_digit Q r hQ hr
  have read := raw_product_digit Q (principalRaw Q) A r hQ hr
  have support := support_at Q A r valid hr
  ipra_rcases (eq_or_ne (gcd r Q) one) as isUnit | nonunit with [hQ, pRead, read, support]
  · let Δ := (gcd r Q ≐ one) :: Γ
    have oneDigit := pRead.eqTrans (eqb_of_eq isUnit)
    have vis := support.eqTrans (eqb_of_eq isUnit)
    have positive : Δ ⊢[PRAAx] le one e := by
      refine Order.lt_of_le_of_ne (zero_le e) (.impI ?_)
      exact succ_ne_zero (vis.wk.eqSymm.eqTrans (zero_bit Prf.hyp0.eqSymm))
    have exactDigit := (eq_add_of_le positive).eqTrans
      ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
    have range : Δ ⊢[PRAAx] lt (monus e one) H :=
      le_congr exactDigit (.eqRefl H) (Order.le_of_lt_succ (rem_lt' (Common.succ_pos H) _))
    have exponent : Δ ⊢[PRAAx] monus a one+monus e one ≐ monus e one :=
      (congrAdd ((congrMonus oneDigit (.eqRefl one)).eqTrans (monus_self one))
        (.eqRefl _)).eqTrans (zero_add _)
    exact read.eqTrans ((digitMul_units H a e (successor_bit oneDigit) vis).eqTrans
      ((congrSucc ((congrAp2 remF exponent (.eqRefl H)).eqTrans
        (rem_small (AnalyticNumberTheory.Order.phi_pos hQ) range))).eqTrans exactDigit.eqSymm))
  · have z := eqb_of_ne nonunit
    exact (read.eqTrans (digit_product_zero_left H a e (zero_bit (pRead.eqTrans z)))).eqTrans
      (zero_of_zero_bit (support.eqTrans z)).eqSymm

private theorem principal_product (Q A : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (valid : Γ ⊢[PRAAx] laws Q A)
    (bounded : Γ ⊢[PRAAx] lt A (rawBound Q (totientT Q))) :
    Γ ⊢[PRAAx] rawProduct Q (principalRaw Q) A ≐ A := by
  apply raw_ext Q _ _ (raw_product_bound Q _ _ hQ) bounded
  ipra_enter [hr] with [hQ, valid] using [subst_laws, subst_principalRaw, subst_rawProduct, subst_totientT]
  exact principal_row (Syn.shift Q) (Syn.shift A) (var 0) hQ valid hr

/-- At an arbitrary base level the added final row is the induced
Legendre ordinal at the exact level q times d. -/
theorem principal_twist_index (q d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] entry (table q d) (count q) ≐ changedIndex d (q*d) (indexOfRaw d (legendreRaw d)) := by
  let Q := q*d
  let j := indexOfRaw d (legendreRaw d)
  let L := changedRaw d Q j
  let A := augmentedRaw q (count q)
  let D := legendreRaw d
  have qpos := Common.pos_of_one_le hq
  have dpos := Common.pos_of_two_le (prime_two hp)
  have Qpos := Common.pos_mul qpos dpos
  have qDiv := dvd_mul' qpos d (dvd_self' qpos)
  have dDiv := dvd_congr (mul_comm d q) (dvd_mul' dpos q (dvd_self' dpos))
  have live := legendre_index_live d hp hodd
  have B : Γ ⊢[PRAAx] laws Q L :=
    .andI (changedRaw_identity dpos Qpos dDiv live.andE₁)
      (.andI (changedRaw_support dpos Qpos dDiv live.andE₁) (changedRaw_product dpos Qpos dDiv live.andE₁))
  have left : Γ ⊢[PRAAx] liftCode q Q A ≐ liftCode q Q (principalRaw q) := by
    ipra_congr (liftCode (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q, .eqRefl Q, augmented_principal q (count q) (.eqRefl _)] using [subst_liftCode]
  have base := left.eqTrans (principal_lift q Q qpos Qpos qDiv)
  have blockRead : Γ ⊢[PRAAx] rawTable D d (totientT d) ≐ sndT (entry (block d) j) := by
    have codeRead : Γ ⊢[PRAAx] rawTable D d (totientT d) ≐ rawTable (rawAt d j) d (totientT d) := by
      ipra_congr (rawTable (var 0) (var 1) (var 2) : PTm 3)
        with [live.andE₂.eqSymm, .eqRefl d, .eqRefl _] using [subst_rawTable]
    exact codeRead.eqTrans (((congrSnd (block_entry d j live.andE₁)).eqTrans (snd_pair _ _)).eqSymm)
  have quadratic : Γ ⊢[PRAAx] liftCode d Q D ≐ L := by
    change Γ ⊢[PRAAx] liftRaw (rawTable D d (totientT d)) d Q ≐ liftRaw (sndT (entry (block d) j)) d Q
    ipra_congr (liftRaw (var 0) (var 1) (var 2) : PTm 3)
      with [blockRead, .eqRefl d, .eqRefl Q] using [subst_liftRaw]
  have reduced : Γ ⊢[PRAAx] twistRaw q d A ≐ rawProduct Q (principalRaw Q) L := by
    change Γ ⊢[PRAAx] rawProduct Q (liftCode q Q A) (liftCode d Q D) ≐ _
    ipra_congr (rawProduct (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl Q, base, quadratic] using [subst_rawProduct]
  have equal := reduced.eqTrans (principal_product Q L Qpos B (changedRaw_bounded d Q j dpos Qpos dDiv live.andE₁))
  have rank : Γ ⊢[PRAAx] twistIndex q d (count q) ≐ changedIndex d Q j := by
    change Γ ⊢[PRAAx] indexOfRaw Q (twistRaw q d A) ≐ indexOfRaw Q L
    ipra_congr (indexOfRaw (var 0) (var 1) : PTm 2)
      with [.eqRefl Q, equal] using [indexOfRaw, LeanProofs.IPRA.Foundations.FilteredEnumeration.rank, subst_ap2]
  exact (table_entry q d (count q) (Order.lt_succ_of_le (le_refl _))).eqTrans rank

/-- At base modulus one every row of the original table is the same
literal Legendre ordinal at d. -/
theorem ordinary_twist_index (d o : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (ho : Γ ⊢[PRAAx] lt o (succ (count (one : PTm n)))) :
    Γ ⊢[PRAAx] entry (table one d) o ≐ indexOfRaw d (legendreRaw d) := by
  let j := indexOfRaw d (legendreRaw d)
  have endpoint : Γ ⊢[PRAAx] o ≐ count (one : PTm n) := by
    ipra_rcases (Order.lt_succ_cases ho) as less | equal
    · exact le_lt_absurd _
        (RetainedCharacterCycle.modulus_at_least_two one o (Common.pos_of_one_le (le_refl one)) less)
        (le_refl two)
    · exact equal
  have normalize : Γ ⊢[PRAAx] changedIndex d (one*d) j ≐ changedIndex d d j := by
    ipra_congr (changedIndex (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl d, one_mul d, .eqRefl j] using [subst_changedIndex]
  exact (entry_congr (.eqRefl _) endpoint).eqTrans
    ((principal_twist_index one d (le_refl one) hp hodd).eqTrans (normalize.eqTrans
      (changed_index_self d j (Common.pos_of_two_le (prime_two hp)) (legendre_index_live d hp hodd).andE₁)))

#print axioms principal_twist_index
#print axioms ordinary_twist_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalTwistOrdinal
