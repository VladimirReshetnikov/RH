import IPRADerivations.AnalyticNumberTheory.GoldbachEuler.GoldbachPhi
import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLegendrePacket
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelExponentPacketValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticOrthogonality
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.BinderTactics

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
open RetainedCharacterDigitProduct (zero_bit successor_bit digit_product_congr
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
  have hp : Γ ⊢[PRAAx] le (P d r) one := by ipra_le! with [sign_bound d r]
  have hm : Γ ⊢[PRAAx] le (M d r) one := by ipra_le! with [sign_bound d r]
  ipra_rcases bit_cases (P d r) hp as hp0 | hp1 with [hm]
  · ipra_rcases bit_cases (M d r) hm as hm0 | hm1 with [hp0]
    · exact .orI₁ (.andI hp0 hm0)
    · exact .orI₂ (.orI₂ (.andI hp0 hm1))
  · have hm0 : _ ⊢[PRAAx] M d r ≐ zero := le_zero_of (by ipra_le! with [hp1, sign_bound d r])
    exact .orI₂ (.orI₁ (.andI hp1 hm0))

private theorem digit_congr (d r p m : PTm n) (hp : Γ ⊢[PRAAx] P d r ≐ p)
    (hm : Γ ⊢[PRAAx] M d r ≐ m) : Γ ⊢[PRAAx] legendreDigit d r ≐ p+B d*m :=
  congrAdd hp (congrMul (.eqRefl _) hm)

private theorem quotient_totient_double (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] quo (totientT d) two + quo (totientT d) two ≐ totientT d := by
  have even := add_right_cancel ((phi_prime hp).eqTrans (odd_of ho))
  have quo := Division.quo_eq_mul (.eqRefl two) even
  ipra_rw! [quo, even]

private theorem multiply_ones (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] digitMulT (totientT d) one (B d) ≐ B d := by
  let H := totientT d
  have pos : Γ ⊢[PRAAx] le one H := Common.one_le_of_pos
    (LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_two_le (prime_two hp)))
  have qlt : Γ ⊢[PRAAx] lt (quo H two) H := Division.quo_lt_of_lt_mul (.eqRefl two) (by ipra_le! with [pos])
  have rem := rem_small (Common.pos_of_one_le pos) qlt
  ipra_rw [digitMul_units H one (B d) (successor_bit (.eqRefl one)) (successor_bit (.eqRefl _)),
    monus_self _, succ_monus_succ _ _, monus_zero _, zero_add _, rem]

private theorem multiply_twos (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] digitMulT (totientT d) (B d) (B d) ≐ one := by
  let H := totientT d
  have hH := LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_two_le (prime_two hp))
  have hrem := (div_mod_unique_at hH (by ipra_ring : Γ ⊢[PRAAx] H ≐ H*one+zero)
    (LeanProofs.IPRA.Order.zero_lt_of_eq_succ hH)).andE₂
  ipra_rw [digitMul_units H (B d) (B d) (successor_bit (.eqRefl _)) (successor_bit (.eqRefl _)),
    succ_monus_succ _ _, monus_zero _, quotient_totient_double d hp ho, hrem]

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
  have run (a : Sign) : Γ ⊢[PRAAx] (P d r ≐ a.plus) ⋏ (M d r ≐ a.minus) ⟶ f :=
    .impI (.impE (.impE (Prf.impI (Prf.impI (h a))).wk Prf.hyp0.andE₁) Prf.hyp0.andE₂)
  refine .orE (sign_cases d r) ((run .absent).wk.impE Prf.hyp0) ?_
  exact .orE Prf.hyp0 ((run .pos).wk.wk.impE Prf.hyp0) ((run .neg).wk.wk.impE Prf.hyp0)

private theorem digit_support (d r : PTm n) :
    Γ ⊢[PRAAx] nonzeroT (legendreDigit d r) ≐ eqb (gcd r d) one := by
  refine with_sign d r (fun a => ?_)
  let Δ := (M d r ≐ a.minus) :: (P d r ≐ a.plus) :: Γ
  have dp : Δ ⊢[PRAAx] P d r ≐ a.plus := Prf.hyp1
  have dm : Δ ⊢[PRAAx] M d r ≐ a.minus := Prf.hyp0
  have digit := (digit_congr d r _ _ dp dm).eqTrans (digit_of_sign d a)
  have unit : Δ ⊢[PRAAx] a.plus+a.minus ≐ eqb (gcd r d) one := by
    ipra_rw [← dp, ← dm, qc_quad_split]
  ipra_rw [digit, ← unit]
  cases a
  · exact (zero_bit (.eqRefl zero)).eqTrans (zero_add zero).eqSymm
  · exact (successor_bit (.eqRefl one)).eqTrans (add_zero one).eqSymm
  · exact (successor_bit (.eqRefl (B d))).eqTrans (zero_add one).eqSymm

private theorem digit_product (d r s : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] legendreDigit d (rem (r*s) d) ≐
      digitMulT (totientT d) (legendreDigit d r) (legendreDigit d s) := by
  refine with_sign d r (fun a => with_sign d s (fun b => ?_))
  let Δ := (M d s ≐ b.minus) :: (P d s ≐ b.plus) :: (M d r ≐ a.minus) :: (P d r ≐ a.plus) :: Γ
  have hP : Δ ⊢[PRAAx] Primes.prime d := hp.wk.wk.wk.wk
  have hO : Δ ⊢[PRAAx] par d ≐ one := ho.wk.wk.wk.wk
  have rp : Δ ⊢[PRAAx] P d r ≐ a.plus := Prf.hyp1.wk.wk
  have rm : Δ ⊢[PRAAx] M d r ≐ a.minus := Prf.hyp0.wk.wk
  have sp : Δ ⊢[PRAAx] P d s ≐ b.plus := Prf.hyp1
  have sm : Δ ⊢[PRAAx] M d s ≐ b.minus := Prf.hyp0
  have p : Δ ⊢[PRAAx] P d (rem (r*s) d) ≐ (times a b).plus := by
    ipra_rw [qc_quad_mul_atP (x := r) (y := s) hP hO, rp, sp, rm, sm, plus_times]
  have m : Δ ⊢[PRAAx] M d (rem (r*s) d) ≐ (times a b).minus := by
    ipra_rw [qc_quad_mul_atM (x := r) (y := s) hP hO, rp, sm, rm, sp, minus_times]
  have rE := (digit_congr d r _ _ rp rm).eqTrans (digit_of_sign d a)
  have sE := (digit_congr d s _ _ sp sm).eqTrans (digit_of_sign d b)
  ipra_rw [digit_congr d _ _ _ p m, digit_of_sign, ← code_times d hP hO a b, ← digit_product_congr _ rE sE]

private theorem half_positive (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) : Γ ⊢[PRAAx] le one (half d) := by
  ipra_rcases zero_or_succ (half d) as hz | hs with [hp, ho]
  · exact le_lt_absurd _ (prime_two hp) (by ipra_le! with [odd_of ho, hz])
  · exact Common.one_le_of_pos hs

def negativeResidue (d : PTm n) : PTm n := LeanProofs.IPRA.Foundations.BoundedReflection.wit quadM d d

/-- The selected quadratic nonresidue is a unit with literal sign −1. -/
theorem negative_residue_parts (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    let r := negativeResidue d
    Γ ⊢[PRAAx] lt r d ⋏ (gcd r d ≐ one) ⋏ (P d r ≐ zero) ⋏ (M d r ≐ one) := by
  intro r
  have sumPos : Γ ⊢[PRAAx] le one (ap2 (sumF quadM) d d) := by
    ipra_rw [quad_orth_neg hp ho]
    exact half_positive d hp ho
  have hsum : Γ ⊢[PRAAx] neg (ap2 (sumF quadM) d d ≐ zero) := by
    ipra_enter [hz] with [sumPos]
    exact lt_zero_absurd _ (le_congr (.eqRefl _) hz sumPos)
  ipra_rcases qor_sum_wit quadM hsum as ⟨hr, hn⟩
  have hm : Γ ⊢[PRAAx] M d r ≐ one :=
    le_antisymm (by ipra_le! with [sign_bound d r]) (OrderTactics.one_le_of_ne_zero hn)
  have hp0 : Γ ⊢[PRAAx] P d r ≐ zero := le_zero_of (by ipra_le! with [hm, sign_bound d r])
  have unit : Γ ⊢[PRAAx] gcd r d ≐ one :=
    Common.eq_of_eqb (by ipra_rw! [← qc_quad_split (Γ := Γ) r d, hp0, hm])
  exact .andI hr (.andI unit (.andI hp0 hm))

/-- A negative digit is at an actual unit of the odd prime field. -/
theorem negative_residue (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    let r := negativeResidue d
    Γ ⊢[PRAAx] lt r d ⋏ (gcd r d ≐ one) ⋏
      (rawDigit (legendreRaw d) (totientT d) r ≐ B d) := by
  intro r
  ipra_rcases negative_residue_parts d hp ho as ⟨hr, unit, hp0, hm⟩
  have hdig : Γ ⊢[PRAAx] rawDigit (legendreRaw d) (totientT d) r ≐ B d := by
    ipra_rw! [raw_digit_at d r (Common.pos_of_two_le (prime_two hp)) hr, digit_congr d r zero one hp0 hm]
  exact .andI hr (.andI unit hdig)

theorem negative_digit_large (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) : Γ ⊢[PRAAx] lt one (B d) := by
  have read := Division.quo_eq_mul (.eqRefl two) (add_right_cancel ((phi_prime hp).eqTrans (odd_of ho)))
  exact lt_congr (.eqRefl one) (congrSucc read.eqSymm) (Common.lt_succ_of_le (half_positive d hp ho))

theorem legendre_retained (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] neg (retention d (legendreRaw d) ≐ zero) := by
  let A := legendreRaw d
  let h := totientT d
  let d' := Syn.shift d
  let d'' := Syn.shift d'
  have hd := Common.pos_of_two_le (prime_two hp)
  have hI : Γ ⊢[PRAAx] formula (identitySyntax A d h) := by
    dsimp only [formula, identitySyntax]
    ipra_rw! [raw_digit_at d (rem one d) hd (rem_lt' hd one), digit_congr d _ _ _ (quad_oneP hp) (quad_oneM hp)]
  have hS : Γ ⊢[PRAAx] formula (.all d (supportSyntax A d h)) := by
    dsimp only [formula, supportSyntax]
    ipra_enter [hr] with [hd] using [A, h, subst_legendreRaw, subst_totientT]
    have right := raw_digit_at d' (var 0) hd hr
    ipra_rw [right]
    exact digit_support d' (var 0)
  have hP : Γ ⊢[PRAAx] formula (.all d (.all d' (productSyntax A d h))) := by
    dsimp only [formula, productSyntax]
    ipra_enter [hr, hs] using [A, h, d', d'', subst_legendreRaw, subst_totientT]
    let Δ := lt (var 0) d'' :: lt (var 1) d'' :: Γ.map (Fm.shift ∘ Fm.shift)
    have hp0 : Γ.map (Fm.shift ∘ Fm.shift) ⊢[PRAAx] Primes.prime d'' := by
      simpa only [← List.map_map] using
        AnalyticNumberTheory.Fermat.prime_shift (AnalyticNumberTheory.Fermat.prime_shift hp)
    have ho0 : Γ.map (Fm.shift ∘ Fm.shift) ⊢[PRAAx] par d'' ≐ one := by
      simpa only [← List.map_map] using qc_shift_odd (qc_shift_odd ho)
    have hp' : Δ ⊢[PRAAx] Primes.prime d'' := hp0.wk.wk
    have ho' : Δ ⊢[PRAAx] par d'' ≐ one := ho0.wk.wk
    have hd' := Common.pos_of_two_le (prime_two hp')
    exact (raw_digit_at d'' (rem (var 1 * var 0) d'') hd' (rem_lt' hd' _)).eqTrans
      ((digit_product d'' (var 1) (var 0) hp' ho').eqTrans
        (digit_product_congr (totientT d'')
          (raw_digit_at d'' (var 1) hd' hr) (raw_digit_at d'' (var 0) hd' hs)).eqSymm)
  have hN : Γ ⊢[PRAAx] formula (.ex d (nonprincipalSyntax A h)) := by
    ipra_rcases negative_residue d hp ho as ⟨hr, _, hdig⟩
    refine .exI (negativeResidue d) ?_
    have large : Γ ⊢[PRAAx] lt one (rawDigit A h (negativeResidue d)) := by
      ipra_le! with [hdig, negative_digit_large d hp ho]
    simpa only [nonprincipalSyntax, formula, LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.lt,
      LeanProofs.IPRA.Foundations.BoundedSyntax.BFm.le, Fm.subst_and, subst_lt, Fm.subst_eq,
      PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subst_rawDigit, Syn.subst_inst_shift,
      Syn.subst_var, Syn.inst_zero, lt, le] using Prf.andI hr large
  exact (GeneratedExponentTables.retention_reflects d A).iffMpr (.andI hI (.andI hS (.andI hP hN)))

/-- The actual quadratic packet is stored at its computed retained rank. -/
theorem legendre_index_live (d : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) :
    let j := indexOfRaw d (legendreRaw d)
    Γ ⊢[PRAAx] lt j (count d) ⋏
      GeneratedExponentTables.rawAt d j ≐ legendreRaw d :=
  indexOfRaw_lookup d (legendreRaw d) (raw_bound d (Common.pos_of_two_le (prime_two hp))) (legendre_retained d hp ho)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLegendreValidity
