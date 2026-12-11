import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealDescendedDigit
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowPeriodicCharacter
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! The exact digit tests for the real character at the smaller conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealDescendedProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (pos_of_cop)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelExponentPacketValidity
  (digitMul_congr digitMul_scale digitMul_units digitMul_zero_left digitMul_zero_right scaleDigit source_product_at source_support_at)
open ChangedLevelUnitProducts (unit_project unit_rem_product)
open GeneratedExponentTables (count retained_validity)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedRealCharacterTable (digit subst_digit digit_exponent)
open PrimeWindowPeriodicCharacter (periodic_digit quotient_divides quotient_le)
open PrimeWindowRealDescendedDigit
  (atOrder subst_atOrder at_order_guard at_order_negative at_order_one totient_half_turn unit_uplift)
open RawCharacterVerifier (digitMulT nonzeroT)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCharacterCycle (unitIndex unitIndex_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

/-- The recoded digit at level (M^2), still indexed by the original
generated character of modulus (M^k). -/
def lowDigit (M k o r : PTm n) : PTm n := atOrder (totientT (M*M)) (digit (pw M k) o r)

ipra_subst lowDigit [subst_atOrder,subst_totientT,subst_digit,PTm.subst_mul,subst_ap2]

private theorem square_three_le (M : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] le (num 3) (M*M) := by
  ipra_le! with [mul_le_mul_right two hM, mul_le_mul_left M hM]

private theorem digit_congr {q o r s : PTm n} (h : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] digit q o r ≐ digit q o s := by
  ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, .eqRefl _, h] using [subst_digit]

private theorem unit_lift (M k r : PTm n) (hM : Γ ⊢[PRAAx] le two M)
    (hu : Γ ⊢[PRAAx] gcd r (M*M) ≐ one) : Γ ⊢[PRAAx] gcd r (pw M k) ≐ one :=
  coprime_pow (pos_of_cop (le_trans (le_succ_self two) (square_three_le M hM)) hu)
    (cop_left (Common.pos_of_two_le hM) hu) k

private theorem unit_down (M k r : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hk : Γ ⊢[PRAAx] le two k)
    (hr : Γ ⊢[PRAAx] lt r (M*M)) (hu : Γ ⊢[PRAAx] gcd r (pw M k) ≐ one) :
    Γ ⊢[PRAAx] gcd r (M*M) ≐ one := by
  have hM' := le_of_lt hM
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  exact (congrGcd (Division.div_mod_of_lt hQ hr).andE₂.eqSymm (.eqRefl _)).eqTrans
    (unit_project hQ (quotient_divides M k hM' hk) hu)

theorem digit_bound (M k o r : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] lt (lowDigit M k o r) (succ (totientT (M*M))) := by
  have hM' := le_of_lt hM
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  exact (at_order_guard (totientT (M*M)) (digit (pw M k) o r) (phi_pos hQ)
    (totient_half_turn _ (square_three_le M hM))).andE₂

theorem support_at (M k o r : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (hr : Γ ⊢[PRAAx] lt r (M*M)) :
    Γ ⊢[PRAAx] nonzeroT (lowDigit M k o r) ≐ eqb (gcd r (M*M)) one := by
  let P := pw M k
  let Q := M*M
  have hM' := le_of_lt hM
  have hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := by ipra_pos [hM] using [Q]
  refine ((at_order_guard (totientT Q) (digit P o r) (phi_pos hQ)
    (totient_half_turn Q (square_three_le M hM))).andE₁).eqTrans
    ((source_support_at P o r ho (lt_of_lt_of_le hr (quotient_le M k hM' hk))).eqTrans ?_)
  ipra_rcases eq_or_ne (gcd r Q) one as hu | hnu with *
  · exact (eqb_of_eq (unit_lift M k r hM hu)).eqTrans (eqb_of_eq hu).eqSymm
  · have hne : _ ⊢[PRAAx] neg (gcd r P ≐ one) := .impI (.impE hnu.wk (unit_down M k r hM.wk hk.wk hr.wk Prf.hyp0))
    exact (eqb_of_ne hne).eqTrans (eqb_of_ne hnu).eqSymm

private theorem nonzero_of_bit {u : PTm n} (h : Γ ⊢[PRAAx] nonzeroT u ≐ one) :
    Γ ⊢[PRAAx] neg (u ≐ zero) :=
  .impI (succ_ne_zero' _ (h.wk.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq Prf.hyp0)))

private theorem zero_of_bit {u : PTm n} (h : Γ ⊢[PRAAx] nonzeroT u ≐ zero) :
    Γ ⊢[PRAAx] u ≐ zero := by
  refine .orE (eq_or_ne u zero) Prf.hyp0 ?_
  exact .botE _ (succ_ne_zero' _ ((Common.eqb_compl_one_of_ne Prf.hyp0).eqSymm.eqTrans h.wk))

private theorem scale_injective (v a b : PTm n) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] neg (a ≐ zero)) (hb : Γ ⊢[PRAAx] neg (b ≐ zero))
    (equal : Γ ⊢[PRAAx] scaleDigit v a ≐ scaleDigit v b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have hExp := Common.mul_cancel_eq (Common.pos_of_one_le hv)
    ((mul_comm v (monus a one)).eqTrans ((succ_inj equal).eqTrans (mul_comm (monus b one) v)))
  ipra_rw [eq_monus_one_add_one ha, eq_monus_one_add_one hb, hExp]

/-- A live low unit digit rescales exactly to the original table digit. -/
theorem uplift_at (M k o r : PTm n) (hM : Γ ⊢[PRAAx] le two M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hr : Γ ⊢[PRAAx] lt r (M*M)) (hu : Γ ⊢[PRAAx] gcd r (M*M) ≐ one) :
    let P := pw M k
    Γ ⊢[PRAAx] digit P o r ≐ scaleDigit (quo (totientT P) (totientT (M*M))) (lowDigit M k o r) := by
  let P := pw M k
  let Q := M*M
  have hM' := le_of_lt hM
  have hP : Γ ⊢[PRAAx] P ≐ succ (pred P) := by ipra_pos [hM] using [P]
  have hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := by ipra_pos [hM] using [Q]
  have hrP := lt_of_lt_of_le hr (quotient_le M k hM' hk)
  exact unit_uplift (totientT P) (totientT Q) (quo (totientT P) (totientT Q)) (digit P o r)
    (totient_half_turn Q (square_three_le M hM)) (totient_scale Q P hQ hP (quotient_divides M k hM' hk)).andE₂
    (nonzero_of_bit ((source_support_at P o r ho hrP).eqTrans (eqb_of_eq (unit_lift M k r hM hu))))
    (digit_exponent P o r hP ho hrP h)

private theorem product_units (M k o r s : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hr : Γ ⊢[PRAAx] lt r (M*M)) (hs : Γ ⊢[PRAAx] lt s (M*M))
    (ur : Γ ⊢[PRAAx] gcd r (M*M) ≐ one) (us : Γ ⊢[PRAAx] gcd s (M*M) ≐ one) :
    let Q := M*M
    let f := lowDigit M k o
    Γ ⊢[PRAAx] f (rem (r*s) Q) ≐ digitMulT (totientT Q) (f r) (f s) := by
  intro Q f
  let P := pw M k
  let H := totientT P
  let L := totientT Q
  let v := quo H L
  let t := rem (r*s) Q
  have hM' := le_of_lt hM
  have hP : Γ ⊢[PRAAx] P ≐ succ (pred P) := by ipra_pos [hM] using [P]
  have hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := by ipra_pos [hM] using [Q]
  have order := quotient_le M k hM' hk
  have scale := totient_scale Q P hQ hP (quotient_divides M k hM' hk)
  have ht := (div_mod_at (x := r*s) hQ).andE₂
  have ut := (unit_rem_product r s hQ).andE₂.impE (.andI ur us)
  have br := (support_at M k o r hM hk ho hr).eqTrans (eqb_of_eq ur)
  have bs := (support_at M k o s hM hk ho hs).eqTrans (eqb_of_eq us)
  have bt := (support_at M k o t hM hk ho ht).eqTrans (eqb_of_eq ut)
  have exact : Γ ⊢[PRAAx] scaleDigit v (f t) ≐ scaleDigit v (digitMulT L (f r) (f s)) :=
    (uplift_at M k o t hM hk ho h ht ut).eqSymm.eqTrans ((periodic_digit M k o (r*s) hM' h4 hk ho h).eqSymm.eqTrans
      ((source_product_at P o r s ho (lt_of_lt_of_le hr order) (lt_of_lt_of_le hs order)).eqTrans
        ((digitMul_congr H (uplift_at M k o r hM hk ho h hr ur) (uplift_at M k o s hM hk ho h hs us)).eqTrans
          (digitMul_scale L H v (f r) (f s) (phi_pos hQ) (phi_pos hP) scale.andE₁ scale.andE₂ br bs))))
  exact scale_injective v _ _ scale.andE₁ (nonzero_of_bit bt)
    (.impI (succ_ne_zero' _ ((digitMul_units L (f r) (f s) br bs).wk.eqSymm.eqTrans Prf.hyp0))) exact

theorem product_at (M k o r s : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hr : Γ ⊢[PRAAx] lt r (M*M)) (hs : Γ ⊢[PRAAx] lt s (M*M)) :
    let Q := M*M
    let f := lowDigit M k o
    Γ ⊢[PRAAx] f (rem (r*s) Q) ≐ digitMulT (totientT Q) (f r) (f s) := by
  intro Q f
  let L := totientT Q
  let t := rem (r*s) Q
  have hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := by ipra_pos [hM] using [Q]
  have ht := (div_mod_at (x := r*s) hQ).andE₂
  have hb := support_at M k o t hM hk ho ht
  have prod := unit_rem_product r s hQ
  ipra_rcases eq_or_ne (gcd r Q) one as ur | nr with *
  · ipra_rcases eq_or_ne (gcd s Q) one as us | ns with *
    · exact product_units M k o r s hM h4 hk ho h hr hs ur us
    · have ht0 : _ ⊢[PRAAx] neg (gcd t Q ≐ one) := .impI (.impE ns.wk (prod.andE₁.wk.impE Prf.hyp0).andE₂)
      have bs := (support_at M k o s hM hk ho hs).eqTrans (eqb_of_ne ns)
      exact (zero_of_bit (hb.eqTrans (eqb_of_ne ht0))).eqTrans (digitMul_zero_right L (f r) (f s) bs).eqSymm
  · have ht0 : _ ⊢[PRAAx] neg (gcd t Q ≐ one) := .impI (.impE nr.wk (prod.andE₁.wk.impE Prf.hyp0).andE₁)
    have br := (support_at M k o r hM hk ho hr).eqTrans (eqb_of_ne nr)
    exact (zero_of_bit (hb.eqTrans (eqb_of_ne ht0))).eqTrans (digitMul_zero_left L (f r) (f s) br).eqSymm

theorem identity_at (M k o : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] lowDigit M k o (rem one (M*M)) ≐ one :=
  at_order_one _ _ ((periodic_digit M k o one hM h4 hk ho h).eqSymm.eqTrans (retained_validity (pw M k) o ho).andE₁)

/-- The original nontrivial digit projects to a nontrivial digit of the
fixed-level character. -/
theorem negative_witness (M k o : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    let P := pw M k
    let Q := M*M
    let w := rem (unitIndex P o) Q
    Γ ⊢[PRAAx] lt w Q ⋏ lt one (lowDigit M k o w) := by
  intro P Q
  let u := unitIndex P o
  let w := rem u Q
  have hM' := le_of_lt hM
  have hP : Γ ⊢[PRAAx] P ≐ succ (pred P) := by ipra_pos [hM] using [P]
  have hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q) := by ipra_pos [hM] using [Q]
  have high := unitIndex_spec P o ho
  exact .andI (div_mod_at (x := u) hQ).andE₂
    (at_order_negative (totientT Q) (digit P o w) (phi_pos hQ) (totient_half_turn Q (square_three_le M hM))
      (lt_congr (.eqRefl _) ((digit_congr (Division.div_mod_of_lt hP high.andE₁).andE₂.eqSymm).eqTrans
        (periodic_digit M k o u hM' h4 hk ho h)) high.andE₂.andE₁))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealDescendedProduct
