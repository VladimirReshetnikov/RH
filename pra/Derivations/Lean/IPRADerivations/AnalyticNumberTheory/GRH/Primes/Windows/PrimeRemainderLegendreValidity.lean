import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendrePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterDigitProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticOrthogonality

/-! The actual packed quadratic character satisfies every generated
nonprincipal verifier law inside iPRA. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendreValidity

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.GoldbachPhi (phi_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (prime_two)
open GeneratedExponentTables (count retention indexOfRaw indexOfRaw_lookup)
open PrimeRemainderLegendrePacket (legendreDigit legendreRaw subst_legendreRaw raw_bound raw_digit_at)
open RawExponentTableProgram (totientT rawDigit subst_totientT subst_rawDigit)
open RawCharacterVerifier (nonzeroT digitMulT identitySyntax supportSyntax productSyntax nonprincipalSyntax)
open RetainedCharacterDigitProduct (subst_nonzeroT zero_bit successor_bit digit_product_congr
  digit_product_one digit_product_zero_left)
open ChangedLevelExponentPacketValidity (digitMul_units digitMul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev P (d i : PTm n) := inst2 quadP i d
private abbrev M (d i : PTm n) := inst2 quadM i d
private abbrev B (d : PTm n) := succ (quo (totientT d) two)

private theorem sign_bound (d r : PTm n) : Γ ⊢[PRAAx] le (P d r+M d r) one :=
  le_congr (qc_quad_split r d).eqSymm (.eqRefl _) (Common.eqb_le_one _ _)

private theorem le_zero_of {x : PTm n} (h : Γ ⊢[PRAAx] le x zero) :
    Γ ⊢[PRAAx] x ≐ zero := (monus_zero x).eqSymm.eqTrans h

private theorem bit_cases (a : PTm n) (h : Γ ⊢[PRAAx] le a one) :
    Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one) :=
  .orE (LeanProofs.IPRA.Order.lt_succ_cases (Common.lt_succ_of_le h))
    (.orI₁ (le_zero_of (LeanProofs.IPRA.Order.le_of_lt_succ Prf.hyp0))) (.orI₂ Prf.hyp0)

private theorem sign_cases (d r : PTm n) :
    Γ ⊢[PRAAx] ((P d r ≐ zero) ⋏ (M d r ≐ zero)) ⋎
      (((P d r ≐ one) ⋏ (M d r ≐ zero)) ⋎ ((P d r ≐ zero) ⋏ (M d r ≐ one))) := by
  have hp : Γ ⊢[PRAAx] le (P d r) one := le_trans (le_add_right (P d r) (M d r)) (sign_bound d r)
  have hm : Γ ⊢[PRAAx] le (M d r) one := le_trans (le_add_left (M d r) (P d r)) (sign_bound d r)
  refine .orE (bit_cases (P d r) hp) ?_ ?_
  · exact .orE (bit_cases (M d r) hm.wk)
      (.orI₁ (.andI Prf.hyp1 Prf.hyp0)) (.orI₂ (.orI₂ (.andI Prf.hyp1 Prf.hyp0)))
  · have hz : (P d r ≐ one) :: Γ ⊢[PRAAx] M d r ≐ zero := le_zero_of (le_of_add_le_add_right
      (le_congr ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (add_comm one _)) (zero_add one).eqSymm (sign_bound d r).wk))
    exact .orI₂ (.orI₁ (.andI Prf.hyp0 hz))

private theorem digit_congr (d r p m : PTm n) (hp : Γ ⊢[PRAAx] P d r ≐ p)
    (hm : Γ ⊢[PRAAx] M d r ≐ m) : Γ ⊢[PRAAx] legendreDigit d r ≐ p+B d*m :=
  congrAdd hp (congrMul (.eqRefl _) hm)

private theorem quotient_totient_double (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] quo (totientT d) two + quo (totientT d) two ≐ totientT d := by
  have even : Γ ⊢[PRAAx] totientT d ≐ two*half d :=
    add_right_cancel ((phi_prime hp).eqTrans (odd_of ho))
  have quo : Γ ⊢[PRAAx] quo (totientT d) two ≐ half d := Division.quo_eq_mul (.eqRefl two) even
  exact (congrAdd quo quo).eqTrans ((by ipra_ring : Γ ⊢[PRAAx] half d+half d ≐ two*half d).eqTrans even.eqSymm)

private theorem multiply_ones (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] digitMulT (totientT d) one (B d) ≐ B d := by
  let H := totientT d
  let h := quo H two
  have pos : Γ ⊢[PRAAx] le one H := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_two_le (prime_two hp)))
  have qlt : Γ ⊢[PRAAx] lt h H := Division.quo_lt_of_lt_mul (.eqRefl two)
    (le_congr (succ_eq_add_one H).eqSymm (by ipra_ring) (add_le_add_left H pos))
  have rem : Γ ⊢[PRAAx] rem h H ≐ h := rem_small (Common.pos_of_one_le pos) qlt
  have e : Γ ⊢[PRAAx] monus (B d) one ≐ h := (succ_monus_succ _ _).eqTrans (monus_zero _)
  exact (digitMul_units H one (B d) (successor_bit (.eqRefl one)) (successor_bit (.eqRefl _))).eqTrans
    (congrSucc ((congrAp2 remF ((congrAdd (monus_self one) e).eqTrans (zero_add h)) (.eqRefl _)).eqTrans rem))

private theorem multiply_twos (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] digitMulT (totientT d) (B d) (B d) ≐ one := by
  let H := totientT d
  have hH := LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_two_le (prime_two hp))
  have e : Γ ⊢[PRAAx] monus (B d) one ≐ quo H two := (succ_monus_succ _ _).eqTrans (monus_zero _)
  exact (digitMul_units H (B d) (B d) (successor_bit (.eqRefl _)) (successor_bit (.eqRefl _))).eqTrans
    (congrSucc ((congrAp2 remF ((congrAdd e e).eqTrans (quotient_totient_double d hp ho)) (.eqRefl _)).eqTrans
      ((div_mod_unique_at hH (by ipra_ring : Γ ⊢[PRAAx] H ≐ H*one+zero)
        (LeanProofs.IPRA.Order.zero_lt_of_eq_succ hH)).andE₂)))

private inductive Sign where | absent | pos | neg

private def Sign.plus {n : ℕ} : Sign → PTm n
  | .pos => one
  | _ => zero
private def Sign.minus {n : ℕ} : Sign → PTm n
  | .neg => one
  | _ => zero
private def Sign.code {n : ℕ} (d : PTm n) : Sign → PTm n
  | .absent => zero
  | .pos => one
  | .neg => B d
private def times : Sign → Sign → Sign
  | .absent, _ | _, .absent => .absent
  | .pos, .pos | .neg, .neg => .pos
  | _, _ => .neg

private theorem digit_of_sign (d : PTm n) (a : Sign) :
    Γ ⊢[PRAAx] a.plus+B d*a.minus ≐ a.code d := by
  cases a <;> simp only [Sign.plus, Sign.minus, Sign.code] <;> ipra_ring

private theorem plus_times (a b : Sign) :
    Γ ⊢[PRAAx] a.plus*b.plus+a.minus*b.minus ≐ (times a b).plus := by
  cases a <;> cases b <;> simp only [Sign.plus, Sign.minus, times] <;> ipra_ring
private theorem minus_times (a b : Sign) :
    Γ ⊢[PRAAx] a.plus*b.minus+a.minus*b.plus ≐ (times a b).minus := by
  cases a <;> cases b <;> simp only [Sign.plus, Sign.minus, times] <;> ipra_ring

private theorem code_times (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (a b : Sign) :
    Γ ⊢[PRAAx] digitMulT (totientT d) (a.code d) (b.code d) ≐ (times a b).code d := by
  cases a <;> cases b <;> simp only [Sign.code, times]
  all_goals first
    | exact digit_product_zero_left _ _ _ (zero_bit (.eqRefl _))
    | exact digitMul_zero_right _ _ _ (zero_bit (.eqRefl _))
    | exact digit_product_one _
    | exact multiply_ones d hp
    | exact (RetainedCharacterDigitProduct.digit_product_comm _ _ _).eqTrans (multiply_ones d hp)
    | exact multiply_twos d hp ho

private theorem with_sign (d r : PTm n) {f : Fm PTm n}
    (h : ∀ a : Sign, (M d r ≐ a.minus) :: (P d r ≐ a.plus) :: Γ ⊢[PRAAx] f) :
    Γ ⊢[PRAAx] f := by
  have run (a : Sign) : ((P d r ≐ a.plus) ⋏ (M d r ≐ a.minus)) :: Γ ⊢[PRAAx] f := by
    have rule : Γ ⊢[PRAAx] (P d r ≐ a.plus) ⟶ ((M d r ≐ a.minus) ⟶ f) := Prf.impI (Prf.impI (h a))
    exact .impE (.impE rule.wk Prf.hyp0.andE₁) Prf.hyp0.andE₂
  refine .orE (sign_cases d r) (run .absent) ?_
  refine .orE Prf.hyp0 ?_ ?_
  · exact .impE (Prf.impI (run .pos)).wk.wk Prf.hyp0
  · exact .impE (Prf.impI (run .neg)).wk.wk Prf.hyp0

private theorem digit_support (d r : PTm n) :
    Γ ⊢[PRAAx] nonzeroT (legendreDigit d r) ≐ eqb (gcd r d) one := by
  refine with_sign d r (fun a => ?_)
  let Δ := (M d r ≐ a.minus) :: (P d r ≐ a.plus) :: Γ
  have dp : Δ ⊢[PRAAx] P d r ≐ a.plus := Prf.hyp1
  have dm : Δ ⊢[PRAAx] M d r ≐ a.minus := Prf.hyp0
  have digit := (digit_congr d r _ _ dp dm).eqTrans (digit_of_sign d a)
  have code : Δ ⊢[PRAAx] nonzeroT (legendreDigit d r) ≐ nonzeroT (a.code d) := by
    ipra_congr (nonzeroT (var 0) : PTm 1) with [digit] using [subst_nonzeroT]
  have unit : Δ ⊢[PRAAx] a.plus+a.minus ≐ eqb (gcd r d) one :=
    (congrAdd dp dm).eqSymm.eqTrans (qc_quad_split r d)
  have sign : Δ ⊢[PRAAx] nonzeroT (a.code d) ≐ a.plus+a.minus := by
    cases a
    · exact (zero_bit (.eqRefl zero)).eqTrans (zero_add zero).eqSymm
    · exact (successor_bit (.eqRefl one)).eqTrans (add_zero one).eqSymm
    · exact (successor_bit (.eqRefl (B d))).eqTrans (zero_add one).eqSymm
  exact code.eqTrans (sign.eqTrans unit)

private theorem digit_product (d r s : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] legendreDigit d (rem (r*s) d) ≐
      digitMulT (totientT d) (legendreDigit d r) (legendreDigit d s) := by
  refine with_sign d r (fun a => with_sign d s (fun b => ?_))
  let Δ := (M d s ≐ b.minus) :: (P d s ≐ b.plus) :: (M d r ≐ a.minus) :: (P d r ≐ a.plus) :: Γ
  have hP : Δ ⊢[PRAAx] Primes.prime d := hp.wk.wk.wk.wk
  have hO : Δ ⊢[PRAAx] par d ≐ one := ho.wk.wk.wk.wk
  have pr := qc_quad_mul_atP (x := r) (y := s) hP hO
  have mr := qc_quad_mul_atM (x := r) (y := s) hP hO
  have rp : Δ ⊢[PRAAx] P d r ≐ a.plus := Prf.hyp1.wk.wk
  have rm : Δ ⊢[PRAAx] M d r ≐ a.minus := Prf.hyp0.wk.wk
  have sp : Δ ⊢[PRAAx] P d s ≐ b.plus := Prf.hyp1
  have sm : Δ ⊢[PRAAx] M d s ≐ b.minus := Prf.hyp0
  have p := pr.eqTrans ((congrAdd (congrMul rp sp) (congrMul rm sm)).eqTrans (plus_times a b))
  have m := mr.eqTrans ((congrAdd (congrMul rp sm) (congrMul rm sp)).eqTrans (minus_times a b))
  have rE := (digit_congr d r _ _ rp rm).eqTrans (digit_of_sign d a)
  have sE := (digit_congr d s _ _ sp sm).eqTrans (digit_of_sign d b)
  exact (digit_congr d _ _ _ p m).eqTrans ((digit_of_sign d (times a b)).eqTrans
    ((code_times d hP hO a b).eqSymm.eqTrans (digit_product_congr _ rE sE).eqSymm))

private theorem half_positive (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) : Γ ⊢[PRAAx] le one (half d) := by
  refine .orE (zero_or_succ (half d)) ?_ (Common.one_le_of_pos Prf.hyp0)
  have e := (odd_of ho.wk).eqTrans
    ((congrAdd (mul_eq_zero_of_right Prf.hyp0) (.eqRefl one)).eqTrans (zero_add one))
  exact le_lt_absurd _ (prime_two hp.wk) (lt_congr e.eqSymm (.eqRefl _) (le_refl two))

def negativeResidue (d : PTm n) : PTm n := LeanProofs.IPRA.Foundations.BoundedReflection.wit quadM d d

/-- The selected quadratic nonresidue is a unit with literal sign −1. -/
theorem negative_residue_parts (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    let r := negativeResidue d
    Γ ⊢[PRAAx] lt r d ⋏ (gcd r d ≐ one) ⋏ (P d r ≐ zero) ⋏ (M d r ≐ one) := by
  intro r
  have sumPos : Γ ⊢[PRAAx] le one (ap2 (sumF quadM) d d) := le_congr (.eqRefl _) (quad_orth_neg hp ho).eqSymm (half_positive d hp ho)
  have hsum : Γ ⊢[PRAAx] neg (ap2 (sumF quadM) d d ≐ zero) :=
    .impI (lt_zero_absurd _ (le_congr (.eqRefl _) Prf.hyp0 sumPos.wk))
  have found := qor_sum_wit quadM hsum
  have hr := found.andE₁
  have hn := found.andE₂
  have hm : Γ ⊢[PRAAx] M d r ≐ one :=
    le_antisymm (le_trans (le_add_left (M d r) (P d r)) (sign_bound d r))
      (LeanProofs.IPRA.Order.lt_of_le_of_ne (zero_le _) (LeanProofs.IPRA.Order.ne_symm hn))
  have hp0 : Γ ⊢[PRAAx] P d r ≐ zero := le_zero_of (le_of_add_le_add_right
      (le_congr (congrAdd (.eqRefl _) hm) (zero_add one).eqSymm (sign_bound d r)))
  have unit : Γ ⊢[PRAAx] gcd r d ≐ one :=
    Common.eq_of_eqb ((qc_quad_split r d).eqSymm.eqTrans
      ((congrAdd hp0 hm).eqTrans (zero_add one)))
  exact .andI hr (.andI unit (.andI hp0 hm))

/-- A negative digit is at an actual unit of the odd prime field. -/
theorem negative_residue (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    let r := negativeResidue d
    Γ ⊢[PRAAx] lt r d ⋏ (gcd r d ≐ one) ⋏
      (rawDigit (legendreRaw d) (totientT d) r ≐ B d) := by
  intro r
  ipra_rcases negative_residue_parts d hp ho as ⟨hr, unit, hp0, hm⟩
  exact .andI hr (.andI unit ((raw_digit_at d r (Common.pos_of_two_le (prime_two hp)) hr).eqTrans
    ((digit_congr d r zero one hp0 hm).eqTrans (by ipra_ring))))

theorem negative_digit_large (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) : Γ ⊢[PRAAx] lt one (B d) := by
  have e : Γ ⊢[PRAAx] totientT d ≐ two*half d := add_right_cancel ((phi_prime hp).eqTrans (odd_of ho))
  have read := Division.quo_eq_mul (.eqRefl two) e
  exact lt_congr (.eqRefl _) (congrSucc read).eqSymm (Common.succ_le_succ (half_positive d hp ho))

theorem legendre_retained (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] neg (retention d (legendreRaw d) ≐ zero) := by
  let A := legendreRaw d
  let h := totientT d
  let d' := Syn.shift d
  let d'' := Syn.shift d'
  have hd := Common.pos_of_two_le (prime_two hp)
  have hI : Γ ⊢[PRAAx] formula (identitySyntax A d h) :=
    (raw_digit_at d (rem one d) hd (rem_lt' hd one)).eqTrans
      ((digit_congr d _ _ _ (quad_oneP hp) (quad_oneM hp)).eqTrans (by ipra_ring))
  have hS : Γ ⊢[PRAAx] formula (.all d (supportSyntax A d h)) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) d' :: Γ.map Fm.shift
    have right : Δ ⊢[PRAAx] rawDigit (legendreRaw d') (totientT d') (var 0) ≐ legendreDigit d' (var 0) :=
      raw_digit_at _ _ (Common.pos_shift hd).wk Prf.hyp0
    have e : Δ ⊢[PRAAx] nonzeroT (rawDigit (legendreRaw d') (totientT d') (var 0)) ≐
        nonzeroT (legendreDigit d' (var 0)) := by
      ipra_congr (nonzeroT (var 0) : PTm 1) with [right] using [subst_nonzeroT]
    simpa only [formula,supportSyntax,A,h,d',Δ,Syn.shift,subst_legendreRaw,subst_totientT] using
      e.eqTrans (digit_support d' (var 0))
  have hP : Γ ⊢[PRAAx] formula (.all d (.all d' (productSyntax A d h))) := by
    refine .allI (.impI (.allI (.impI ?_)))
    let r : PTm (n+2) := var 1
    let s : PTm (n+2) := var 0
    let L := lt (var 0) d'
    let Δ := lt s d'' :: (L :: Γ.map Fm.shift).map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r d'' := (LeanProofs.IPRA.Order.shift_lt
      (show (L :: Γ.map Fm.shift) ⊢[PRAAx] L from Prf.hyp0)).wk
    have hs : Δ ⊢[PRAAx] lt s d'' := Prf.hyp0
    have hp' : Δ ⊢[PRAAx] Primes.prime d'' :=
      (AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp)).wk.wk
    have ho' : Δ ⊢[PRAAx] par d'' ≐ one := (qc_shift_odd (qc_shift_odd ho)).wk.wk
    have hd' := Common.pos_of_two_le (prime_two hp')
    have rr := raw_digit_at d'' r hd' hr
    have ss := raw_digit_at d'' s hd' hs
    have product := (raw_digit_at d'' (rem (r*s) d'') hd' (rem_lt' hd' _)).eqTrans
      ((digit_product d'' r s hp' ho').eqTrans (digit_product_congr (totientT d'') rr ss).eqSymm)
    simpa only [formula,productSyntax,A,h,d'',d',Δ,L,r,s,Syn.shift,
      subst_legendreRaw,subst_totientT,List.map_cons] using product
  have hN : Γ ⊢[PRAAx] formula (.ex d (nonprincipalSyntax A h)) := by
    have negRow := negative_residue d hp ho
    refine .exI (negativeResidue d) ?_
    have large := lt_congr (.eqRefl _) negRow.andE₂.andE₂.eqSymm (negative_digit_large d hp ho)
    simpa only [nonprincipalSyntax,formula,LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.lt,
      LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.le,Fm.subst_and,subst_lt,Fm.subst_eq,
      PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_rawDigit,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero,lt,le] using Prf.andI negRow.andE₁ large
  exact (GeneratedExponentTables.retention_reflects d A).iffMpr
    (.andI hI (.andI hS (.andI hP hN)))

/-- The actual quadratic packet is stored at its computed retained rank. -/
theorem legendre_index_live (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    let j := indexOfRaw d (legendreRaw d)
    Γ ⊢[PRAAx] lt j (count d) ⋏
      GeneratedExponentTables.rawAt d j ≐ legendreRaw d :=
  indexOfRaw_lookup d (legendreRaw d) (raw_bound d (Common.pos_of_two_le (prime_two hp))) (legendre_retained d hp ho)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendreValidity
