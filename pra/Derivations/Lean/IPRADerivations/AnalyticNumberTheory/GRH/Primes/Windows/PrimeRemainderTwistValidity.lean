import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendreValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistOrdinal
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterRawExtensionality

/-! The finite Legendre twist of every augmented ordinal is live in
the actual generated table at the product modulus, inside iPRA. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistValidity

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small crt_surj crt_reduced_inv)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open ChangedLevelExponentPacket (liftRaw liftDigit subst_liftRaw liftDigitsBounded liftRaw_bounded
  liftRaw_table_entry changedRaw)
open ChangedLevelExponentPacketValidity (changedRaw_digit_unit subst_changedRaw changedRaw_identity changedRaw_support
  changedRaw_product digitMul_units)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (block block_entry rawAt count retention retention_reflects indexOfRaw indexOfRaw_lookup)
open PrimeRemainderLegendrePacket (legendreRaw subst_legendreRaw)
open PrimeRemainderLegendreValidity (legendre_index_live negativeResidue negative_residue negative_digit_large)
open PrimeRemainderTwistOrdinal (twistIndex twistRaw table table_entry)
open RawExponentTableProgram (rawBound rawDigit rawTable totientT subst_rawDigit subst_rawTable
  subst_totientT rawTable_entry)
open RawCharacterVerifier (nonzeroT digitMulT nonprincipalSyntax)
open RetainedCharacterPrincipalCode (principalRaw principal_bound principal_digit principal_laws)
open RetainedCharacterAugmentedTable (augmentedRaw augmented_retained augmented_principal)
open RetainedCharacterDigitProduct (successor_bit digit_product_congr)
open RetainedCharacterRawExtensionality (raw_ext)
open RetainedCharacterRawProduct (laws subst_laws identity_at rawProduct raw_product_bound raw_product_digit raw_product_laws)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem principal_lift_digit (q Q r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] liftDigit (rawTable (principalRaw q) q (totientT q)) q Q r ≐ eqb (gcd r Q) one := by
  let b := eqb (gcd r Q) one
  refine .orE (Common.eqb_zero_or_one (gcd r Q) one) ?_ ?_
  · exact (mul_eq_zero_of_left Prf.hyp0).eqTrans Prf.hyp0.eqSymm
  · let Δ := (b ≐ one) :: Γ
    have U : Δ ⊢[PRAAx] b ≐ one := Prf.hyp0
    have u : Δ ⊢[PRAAx] gcd (rem r q) q ≐ one := unit_project hq.wk hdiv.wk (Common.eq_of_eqb U)
    have hr : Δ ⊢[PRAAx] lt (rem r q) q := rem_lt' hq.wk r
    have e := (rawTable_entry (principalRaw q) q (totientT q) (rem r q) hr).eqTrans
      ((principal_digit q (rem r q) hq.wk hr).eqTrans (eqb_of_eq u))
    have scale := congrMul ((congrMonus e (.eqRefl _)).eqTrans (monus_self one))
      (Prf.eqRefl (quo (totientT Q) (totientT q)))
    exact (congrMul U (congrSucc (scale.eqTrans (zero_mul _)))).eqTrans
      ((one_mul one).eqTrans U.eqSymm)

private theorem principal_lift_bounded (q Q : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] liftDigitsBounded (rawTable (principalRaw q) q (totientT q)) q Q := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let Q' := Syn.shift Q
  let r : PTm (n+1) := var 0
  let Δ := lt r Q' :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] q' ≐ succ (pred q') := (Common.pos_shift hq).wk
  have hQ' : Δ ⊢[PRAAx] Q' ≐ succ (pred Q') := (Common.pos_shift hQ).wk
  have div' : Δ ⊢[PRAAx] dvd q' Q' := (Gcd.shift_dvd hdiv).wk
  have bit := principal_lift_digit q' Q' r hq' div'
  have phi : Δ ⊢[PRAAx] le one (totientT Q') :=
    Common.one_le_of_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos hQ')
  have good := lt_congr bit.eqSymm (.eqRefl (succ (totientT Q')))
    (Common.lt_succ_of_le (le_trans (Common.eqb_le_one (gcd r Q') one) phi))
  simpa only [q',Q',r,Δ,Syn.shift,subst_rawTable,subst_totientT,
    RetainedCharacterPrincipalCode.subst_principalRaw,PTm.subst_succ] using good

/-- Lifting the literal principal packet returns the literal target
principal code, including a source modulus of one. -/
theorem principal_lift (q Q : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] liftRaw (rawTable (principalRaw q) q (totientT q)) q Q ≐ principalRaw Q := by
  let C := rawTable (principalRaw q) q (totientT q)
  let A := liftRaw C q Q
  let q' := Syn.shift q
  let Q' := Syn.shift Q
  let C' := rawTable (principalRaw q') q' (totientT q')
  let r : PTm (n+1) := var 0
  let Δ := lt r Q' :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] q' ≐ succ (pred q') := (Common.pos_shift hq).wk
  have hQ' : Δ ⊢[PRAAx] Q' ≐ succ (pred Q') := (Common.pos_shift hQ).wk
  have div' : Δ ⊢[PRAAx] dvd q' Q' := (Gcd.shift_dvd hdiv).wk
  have bit : Δ ⊢[PRAAx] liftDigit C' q' Q' r ≐ eqb (gcd r Q') one :=
    principal_lift_digit q' Q' r hq' div'
  have bounds := principal_lift_bounded q Q hq hQ hdiv
  refine raw_ext Q A (principalRaw Q) (liftRaw_bounded C q Q bounds) (principal_bound Q hQ)
    (.allI (.impI ?_))
  have bound' := principal_lift_bounded q' Q' hq' hQ' div'
  have hr : Δ ⊢[PRAAx] lt r Q' := Prf.hyp0
  let A' := liftRaw C' q' Q'
  have read := (rawTable_entry A' Q' (totientT Q') r hr).eqSymm.eqTrans
    (liftRaw_table_entry C' q' Q' r bound' hr)
  have e := read.eqTrans (bit.eqTrans (principal_digit Q' r hQ' hr).eqSymm)
  simpa only [A,A',C,C',q',Q',r,Δ,Syn.shift,subst_liftRaw,subst_rawTable,
    subst_totientT,RetainedCharacterPrincipalCode.subst_principalRaw] using e

private def liftCode (q Q A : PTm n) : PTm n :=
  liftRaw (rawTable A q (totientT q)) q Q

ipra_subst liftCode [subst_liftRaw,subst_rawTable,subst_totientT]

private abbrev digit (Q A r : PTm n) : PTm n := rawDigit A (totientT Q) r

private theorem code_congr (q Q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] liftCode q Q A ≐ liftCode q Q B := by
  ipra_congr (liftCode (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q,.eqRefl Q,h] using [subst_liftCode]

private theorem digit_congr (Q r : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] digit Q A r ≐ digit Q B r := by
  ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
    with [h,.eqRefl (totientT Q),.eqRefl r] using [subst_rawDigit]

private theorem laws_congr (Q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B)
    (hA : Γ ⊢[PRAAx] laws Q A) : Γ ⊢[PRAAx] laws Q B := by
  have e := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (laws (var 0) (var 1) : Fm PTm 2) ![Q,A] ![Q,B]
    (fun i => by fin_cases i; exact .eqRefl Q; exact h)
  simpa only [subst_laws,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
    e (by simpa only [subst_laws,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using hA)

private theorem lift_code_stored (q Q i A : PTm n) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hA : Γ ⊢[PRAAx] A ≐ rawAt q i) : Γ ⊢[PRAAx] liftCode q Q A ≐ changedRaw q Q i := by
  let C := sndT (entry (block q) i)
  have hC : Γ ⊢[PRAAx] C ≐ rawTable (rawAt q i) q (totientT q) :=
    (congrSnd (block_entry q i hi)).eqTrans (snd_pair _ _)
  have lifted : Γ ⊢[PRAAx] liftCode q Q (rawAt q i) ≐ changedRaw q Q i := by
    change Γ ⊢[PRAAx] liftRaw (rawTable (rawAt q i) q (totientT q)) q Q ≐ liftRaw C q Q
    ipra_congr (liftRaw (var 0) (var 1) (var 2) : PTm 3)
      with [hC.eqSymm,.eqRefl q,.eqRefl Q] using [subst_liftRaw]
  exact (code_congr q Q hA).eqTrans lifted

private theorem lifted_retained_laws (q Q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q)) :
    Γ ⊢[PRAAx] laws Q (changedRaw q Q i) :=
  .andI (changedRaw_identity hq hQ hdiv hi)
    (.andI (changedRaw_support hq hQ hdiv hi) (changedRaw_product hq hQ hdiv hi))

private theorem base_lift_laws (q Q i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] le two Q)
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    Γ ⊢[PRAAx] laws Q (liftCode q Q (augmentedRaw q i)) := by
  have hQ' := Common.pos_of_two_le hQ
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases hi) ?_ ?_
  · have raw : (lt i (count q)) :: Γ ⊢[PRAAx] liftCode q Q (augmentedRaw q i) ≐ changedRaw q Q i :=
      lift_code_stored q Q i (augmentedRaw q i) Prf.hyp0 (augmented_retained q i Prf.hyp0)
    exact laws_congr Q raw.eqSymm (lifted_retained_laws q Q i hq.wk hQ'.wk hdiv.wk Prf.hyp0)
  · have raw : (i ≐ count q) :: Γ ⊢[PRAAx] liftCode q Q (augmentedRaw q i) ≐ principalRaw Q :=
      (code_congr q Q (augmented_principal q i Prf.hyp0)).eqTrans
      (principal_lift q Q hq.wk hQ'.wk hdiv.wk)
    exact laws_congr Q raw.eqSymm (principal_laws Q hQ.wk)

private theorem scale_unit (q Q i r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (count q))
    (hr : Γ ⊢[PRAAx] lt r Q) (hu : Γ ⊢[PRAAx] gcd r Q ≐ one) :
    Γ ⊢[PRAAx] digit Q (changedRaw q Q i) r ≐
      succ (monus (digit q (rawAt q i) (rem r q)) one * quo (totientT Q) (totientT q)) :=
  changedRaw_digit_unit hq hQ hdiv hi r hr (eqb_of_eq hu)

private theorem base_lift_one (q Q i r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hdiv : Γ ⊢[PRAAx] dvd q Q) (hi : Γ ⊢[PRAAx] lt i (succ (count q)))
    (hr : Γ ⊢[PRAAx] lt r Q) (hu : Γ ⊢[PRAAx] gcd r Q ≐ one)
    (he : Γ ⊢[PRAAx] rem r q ≐ rem one q) :
    Γ ⊢[PRAAx] digit Q (liftCode q Q (augmentedRaw q i)) r ≐ one := by
  refine .orE (LeanProofs.IPRA.Order.lt_succ_cases hi) ?_ ?_
  · let Δ := lt i (count q) :: Γ
    have hid : Δ ⊢[PRAAx] digit q (rawAt q i) (rem r q) ≐ one := by
      have e : Δ ⊢[PRAAx] digit q (rawAt q i) (rem r q) ≐ digit q (rawAt q i) (rem one q) := by
        ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
          with [.eqRefl (rawAt q i),.eqRefl (totientT q),he.wk] using [subst_rawDigit]
      exact e.eqTrans (identity_at q (rawAt q i) (RetainedCharacterRawProduct.retained_laws q i Prf.hyp0))
    have raw : Δ ⊢[PRAAx] liftCode q Q (augmentedRaw q i) ≐ changedRaw q Q i :=
      lift_code_stored q Q i (augmentedRaw q i) Prf.hyp0 (augmented_retained q i Prf.hyp0)
    exact (digit_congr Q r raw).eqTrans ((scale_unit q Q i r hq.wk hQ.wk hdiv.wk Prf.hyp0 hr.wk hu.wk).eqTrans
      (congrSucc ((congrMul ((congrMonus hid (.eqRefl _)).eqTrans (monus_self one)) (.eqRefl _)).eqTrans (zero_mul _))))
  · let Δ := (i ≐ count q) :: Γ
    have raw : Δ ⊢[PRAAx] liftCode q Q (augmentedRaw q i) ≐ principalRaw Q :=
      (code_congr q Q (augmented_principal q i Prf.hyp0)).eqTrans (principal_lift q Q hq.wk hQ.wk hdiv.wk)
    exact (digit_congr Q r raw).eqTrans ((principal_digit Q r hQ.wk hr.wk).eqTrans (eqb_of_eq hu.wk))

private theorem legendre_lift_laws (d Q : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdiv : Γ ⊢[PRAAx] dvd d Q) :
    Γ ⊢[PRAAx] laws Q (liftCode d Q (legendreRaw d)) := by
  let j := indexOfRaw d (legendreRaw d)
  have live := legendre_index_live d hp hodd
  have raw := lift_code_stored d Q j (legendreRaw d) live.andE₁ live.andE₂.eqSymm
  exact laws_congr Q raw.eqSymm
    (lifted_retained_laws d Q j (Common.pos_of_two_le (prime_two hp)) hQ hdiv live.andE₁)

private theorem legendre_lift_negative (d Q r : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hdiv : Γ ⊢[PRAAx] dvd d Q)
    (hr : Γ ⊢[PRAAx] lt r Q) (hu : Γ ⊢[PRAAx] gcd r Q ≐ one)
    (hs : Γ ⊢[PRAAx] lt one (digit d (legendreRaw d) (rem r d))) :
    Γ ⊢[PRAAx] lt one (digit Q (liftCode d Q (legendreRaw d)) r) := by
  let j := indexOfRaw d (legendreRaw d)
  have hd := Common.pos_of_two_le (prime_two hp)
  have live := legendre_index_live d hp hodd
  have raw := lift_code_stored d Q j (legendreRaw d) live.andE₁ live.andE₂.eqSymm
  have lifted := (digit_congr Q r raw).eqTrans (scale_unit d Q j r hd hQ hdiv live.andE₁ hr hu)
  have h := lt_congr (.eqRefl _) (digit_congr d (rem r d) live.andE₂.eqSymm) hs
  have pos := Common.one_le_mul _ _ (Common.one_le_monus_of_lt _ _ h) (totient_scale d Q hd hQ hdiv).andE₁
  exact lt_congr (.eqRefl _) lifted.eqSymm (Common.succ_le_succ pos)

private theorem target_two (q d : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] le two (q*d) :=
  le_trans (prime_two hp) (le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d hq))

private theorem divisor_self_mul (q d : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] dvd q (q*d) :=
  DiophantineNumberTheory.Coprime.dvd_mul' hq d (DiophantineNumberTheory.Coprime.dvd_self' hq)

private theorem np_intro (Q A r : PTm n) (hr : Γ ⊢[PRAAx] lt r Q)
    (hn : Γ ⊢[PRAAx] lt one (digit Q A r)) :
    Γ ⊢[PRAAx] formula (.ex Q (nonprincipalSyntax A (totientT Q))) := by
  refine .exI r ?_
  simpa only [nonprincipalSyntax,formula,LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.lt,
    LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_rawDigit,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero,lt,le] using Prf.andI hr hn

private theorem digit_mul_one (H E : PTm n) (hH : Γ ⊢[PRAAx] H ≐ succ (pred H))
    (hp : Γ ⊢[PRAAx] le one E) (hE : Γ ⊢[PRAAx] le E H) :
    Γ ⊢[PRAAx] digitMulT H one E ≐ E := by
  let e := monus E one
  have eE : Γ ⊢[PRAAx] E ≐ succ e :=
    (eq_add_of_le hp).eqTrans ((add_comm one e).eqTrans (succ_eq_add_one e).eqSymm)
  have eh : Γ ⊢[PRAAx] lt e H := le_congr eE (.eqRefl _) hE
  exact (digitMul_units H one E (successor_bit (.eqRefl one)) (successor_bit eE)).eqTrans
    ((congrSucc ((congrAp2 remF ((congrAdd (monus_self one) (.eqRefl e)).eqTrans (zero_add e))
      (.eqRefl H)).eqTrans (rem_small hH eh))).eqTrans eE.eqSymm)

private theorem product_negative (Q A B r : PTm n) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hr : Γ ⊢[PRAAx] lt r Q) (ha : Γ ⊢[PRAAx] digit Q A r ≐ one)
    (hb : Γ ⊢[PRAAx] lt one (digit Q B r)) :
    Γ ⊢[PRAAx] lt one (digit Q (rawProduct Q A B) r) := by
  let H := totientT Q
  let E := digit Q B r
  have hH := LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos hQ
  have bound : Γ ⊢[PRAAx] le E H := LeanProofs.IPRA.Order.le_of_lt_succ (rem_lt' (Common.succ_pos H) _)
  have e := (raw_product_digit Q A B r hQ hr).eqTrans
    ((digit_product_congr H ha (.eqRefl E)).eqTrans
      (digit_mul_one H E hH (le_trans Common.one_le_two hb) bound))
  exact lt_congr (.eqRefl _) e.eqSymm hb

private theorem subst_negative_residue {m : ℕ} (σ : Fin n → PTm m) (d : PTm n) :
    Syn.subst σ (negativeResidue d) = negativeResidue (Syn.subst σ d) := by
  simp only [negativeResidue,Search.mu,subst_ap2]

private theorem subst_nonprincipal {m : ℕ} (σ : Fin n → PTm m) (Q A : PTm n) :
    (formula (.ex Q (nonprincipalSyntax A (totientT Q)))).subst σ =
      formula (.ex (Syn.subst σ Q) (nonprincipalSyntax (Syn.subst σ A) (totientT (Syn.subst σ Q)))) := by
  simp only [← LeanProofs.IPRA.Foundations.BoundedSyntax.formula_subst,
    LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.subst,nonprincipalSyntax,
    LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.lt,LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.le,
    subst_rawDigit,subst_totientT,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Syn.up_zero,LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']

private theorem twist_nonprincipal (q d i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    Γ ⊢[PRAAx] formula (.ex (q*d) (nonprincipalSyntax (twistRaw q d (augmentedRaw q i)) (totientT (q*d)))) := by
  let sh (x : PTm n) := Syn.shift x
  let u := negativeResidue d
  let r : PTm (n+1) := var 0
  let H := lt r (sh (q*d)) ⋏ ((rem r (sh q) ≐ sh (rem one q)) ⋏ (rem r (sh d) ≐ sh u))
  let Δ := H :: Γ.map Fm.shift
  let q' := sh q
  let d' := sh d
  let Q' := q'*d'
  have hq0 := Common.pos_of_one_le hq
  have hd0 := Common.pos_of_two_le (prime_two hp)
  have negAt := negative_residue d hp ho
  refine Prf.exE (crt_surj hq0 hd0 hc (rem_lt' hq0 one) negAt.andE₁) ?_
  have w : Δ ⊢[PRAAx] H := Prf.hyp0
  have hr : Δ ⊢[PRAAx] lt r Q' := by
    simpa only [H,Q',q',d',sh,Syn.shift,PTm.subst_mul] using w.andE₁
  have hq' : Δ ⊢[PRAAx] q' ≐ succ (pred q') := (Common.pos_shift hq0).wk
  have hp' : Δ ⊢[PRAAx] Primes.prime d' := (AnalyticNumberTheory.Fermat.prime_shift hp).wk
  have hd' := Common.pos_of_two_le (prime_two hp')
  have ho' : Δ ⊢[PRAAx] par d' ≐ one := (qc_shift_odd ho).wk
  have live : Δ ⊢[PRAAx] lt (sh i) (succ (count q')) := by
    simpa only [q',sh,Syn.shift,GeneratedExponentTables.subst_count,PTm.subst_succ] using
      (LeanProofs.IPRA.Order.shift_lt hi).wk (ψ := H)
  have erq : Δ ⊢[PRAAx] rem r q' ≐ rem one q' := by
    simpa only [H,q',sh,Syn.shift,subst_ap2,PTm.subst_succ,PTm.subst_zero] using w.andE₂.andE₁
  have erd : Δ ⊢[PRAAx] rem r d' ≐ negativeResidue d' := by
    simpa only [H,d',u,sh,Syn.shift,subst_negative_residue] using w.andE₂.andE₂
  have negAt' := negative_residue d' hp' ho'
  have copq := (congrGcd erq (.eqRefl q')).eqTrans
    ((LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative.gcd_rem hq' one).eqTrans (gcd_one_left q'))
  have copd := (congrGcd erd (.eqRefl d')).eqTrans negAt'.andE₂.andE₁
  have unit := crt_reduced_inv hq' hd' copq copd
  have hQ' := Common.pos_mul hq' hd'
  have left := base_lift_one q' Q' (sh i) r hq' hQ' (divisor_self_mul q' d' hq') live hr unit erq
  have reach : Δ ⊢[PRAAx] digit d' (legendreRaw d') (rem r d') ≐
      digit d' (legendreRaw d') (negativeResidue d') := by
    ipra_congr (rawDigit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl (legendreRaw d'),.eqRefl (totientT d'),erd] using [subst_rawDigit]
  have negative := lt_congr (.eqRefl _) (reach.eqTrans negAt'.andE₂.andE₂).eqSymm (negative_digit_large d' hp' ho')
  have divd := dvd_congr (mul_comm d' q') (divisor_self_mul d' q' hd')
  have right := legendre_lift_negative d' Q' r hp' ho' hQ' divd hr unit negative
  have large := product_negative Q' _ _ r hQ' hr left right
  have out := np_intro Q' (twistRaw q' d' (augmentedRaw q' (sh i))) r hr large
  simpa only [Δ,H,r,Q',q',d',sh,Syn.shift,Fm.shift,subst_nonprincipal,PTm.subst_mul,
    PrimeRemainderTwistOrdinal.subst_twistRaw,RetainedCharacterAugmentedTable.subst_augmentedRaw] using out

/-- Every computed quadratic-twist rank in the original table is live
in the generated nonprincipal block, with exact raw code readback. -/
theorem twist_index_live (q d i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    let Q := q*d
    let j := twistIndex q d i
    Γ ⊢[PRAAx] lt j (count Q) ⋏ rawAt Q j ≐ twistRaw q d (augmentedRaw q i) := by
  intro Q j
  let A := liftCode q Q (augmentedRaw q i)
  let B := liftCode d Q (legendreRaw d)
  let C := twistRaw q d (augmentedRaw q i)
  have qPos := Common.pos_of_one_le hq
  have dPos := Common.pos_of_two_le (prime_two hp)
  have hQ2 := target_two q d hq hp
  have hQ := Common.pos_of_two_le hQ2
  have hL := base_lift_laws q Q i qPos hQ2 (divisor_self_mul q d qPos) hi
  have hR := legendre_lift_laws d Q hp ho hQ (dvd_congr (mul_comm d q) (divisor_self_mul d q dPos))
  have laws : Γ ⊢[PRAAx] laws Q C := raw_product_laws Q A B hQ2 hL hR
  have kept := (retention_reflects Q C).iffMpr
    (.andI laws.andE₁ (.andI laws.andE₂.andE₁ (.andI laws.andE₂.andE₂ (twist_nonprincipal q d i hq hp ho hc hi))))
  exact indexOfRaw_lookup Q C (raw_product_bound Q A B hQ) kept

/-- The actual center observation supplies a live original retained
ordinal at each augmented source row. -/
theorem twist_table_live (q d i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (succ (count q))) :
    Γ ⊢[PRAAx] lt (entry (table q d) i) (count (q*d)) ⋏
      rawAt (q*d) (entry (table q d) i) ≐ twistRaw q d (augmentedRaw q i) := by
  have live := twist_index_live q d i hq hp ho hc hi
  have read := table_entry q d i hi
  have raw : Γ ⊢[PRAAx] rawAt (q*d) (entry (table q d) i) ≐ rawAt (q*d) (twistIndex q d i) := by
    ipra_congr (rawAt (var 0) (var 1) : PTm 2)
      with [.eqRefl (q*d),read] using [GeneratedExponentTables.subst_rawAt]
  exact .andI (lt_congr read.eqSymm (.eqRefl _) live.andE₁) (raw.eqTrans live.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistValidity
