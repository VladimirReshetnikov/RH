import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.NaturalMinimum

/-! # Bounding weighted quotients along geometric progressions

Let the denominator grow by at least a factor of t+1 at each step.
A term at denominator y is either zero or bounded by B times ⌊F/y⌋
with L ≤ V y. The sum, multiplied by t L, is at most (t+1) B V F.
The estimate allows arbitrary omissions, including every small denominator.
The proof keeps the unused part of a capped quotient after each step. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum

open_ipra
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum subst_minimum minimum_mono)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet_left meet_le_left meet_le_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowed (F B L V y a : PTm n) : Fm PTm n :=
  a ≐ zero ⋎ (le L (V*y) ⋏ le a (B*quo F y))

ipra_subst allowed [quo,subst_ap2]

theorem quotient_step (F B L V t y z a : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (growth : Γ ⊢[PRAAx] le (succ t*y) z)
    (row : Γ ⊢[PRAAx] allowed F B L V y a) :
    Γ ⊢[PRAAx] le (t*L*a + succ t*B*minimum (L*quo F z) (V*F))
      (succ t*B*minimum (L*quo F y) (V*F)) := by
  have hz := le_trans (Common.one_le_mul _ _ (Common.one_le_succ t) hy) growth
  have ratio : Γ ⊢[PRAAx] le (succ t*quo F z) (quo F y) := by
    apply Division.le_quo_of_mul_le (Common.pos_of_one_le hy)
    have top := Division.mul_quo_le (x := F) (Common.pos_of_one_le hz)
    ipra_le 𝔞 (quo F z)*sl growth + sl top
  unfold allowed at row
  ipra_rcases row as off | hit with [hy,ratio]
  · have smaller := le_trans (mul_le_mul_right (quo F z) (Common.one_le_succ t)) ratio
    have mono := minimum_mono (mul_le_mul_left L
      (le_congr (one_mul _) (.eqRefl _) smaller)) (V*F)
    ipra_rw [off,mul_zero,zero_add]
    exact mul_le_mul_left _ mono
  · let Δ := (le L (V*y) ⋏ le a (B*quo F y)) :: Γ
    have fits : Δ ⊢[PRAAx] le (L*quo F y) (V*F) := by
      have top := Division.mul_quo_le (x := F) (Common.pos_of_one_le hy)
      ipra_le 𝔞 (quo F y)*sl hit.andE₁ + 𝔞 V*sl top
    have cap := meet_left fits
    have clip : Δ ⊢[PRAAx] le (minimum (L*quo F z) (V*F)) (L*quo F z) :=
      meet_le_left _ _
    ipra_rw [cap]
    ipra_le 𝔞 (t*L)*sl hit.andE₂ + 𝔞 (L*B)*sl ratio + 𝔞 (succ t*B)*sl clip

private theorem next_power (p s t i : PTm n) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s)) :
    Γ ⊢[PRAAx] le (succ t*pw p (succ (s*i))) (pw p (succ (s*succ i))) := by
  have e : Γ ⊢[PRAAx] succ (s*succ i) ≐ succ (s*i)+s := by ipra_ring
  have next := (congrAp2 powF e (.eqRefl p)).eqTrans (pw_add p (succ (s*i)) s)
  exact le_congr (mul_comm _ _) next.eqSymm (mul_le_mul_left _ rate)

private theorem partial_sum (f : PTm 2) (x F B L V p s t r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      allowed (Syn.shift F) (Syn.shift B) (Syn.shift L) (Syn.shift V)
        (pw (Syn.shift p) (succ (Syn.shift s * var 0))) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (t*L*ap2 (sumF f) r x +
      succ t*B*minimum (L*quo F (pw p (succ (s*r)))) (V*F)) (succ t*B*(V*F)) := by
  ipra_induct_upto r (le_QF _ _) using [subst_minimum,pw,quo,subst_ap2]
  · ipra_rw [sum_zero,mul_zero,zero_add]
    exact mul_le_mul_left _ (meet_le_right _ _)
  · ipra_step [ih,hi] with [hp,rate] using [subst_minimum,pw,quo,subst_ap2]
    ipra_scope i sh Δ shifting [p,s,t]
    have step := quotient_step _ _ _ _ _ _ _ _ (pw_one_le hp _) (next_power p' s' t' i rate)
      (rows.allOpen.wk.wk.impE hi)
    ipra_rw [sum_succ',mul_add,add_assoc]
    exact le_trans (add_le_add_left _ step) ih

theorem sum_le (f : PTm 2) (x F B L V p s t r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      allowed (Syn.shift F) (Syn.shift B) (Syn.shift L) (Syn.shift V)
        (pw (Syn.shift p) (succ (Syn.shift s * var 0))) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (t*L*ap2 (sumF f) r x) (succ t*B*(V*F)) :=
  le_trans (le_add_right _ _) (partial_sum f x F B L V p s t r hp rate rows)

/-- Only denominators below the scale L/V need a vanishing test.
This formulation also makes sense for V = 0. -/
def skipped (f : PTm 2) (x L V p s r : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    lt (Syn.shift V * pw (Syn.shift p) (succ (Syn.shift s * var 0))) (Syn.shift L) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ zero)

private theorem allowed_of_bound (F B L V y a : PTm n)
    (early : Γ ⊢[PRAAx] lt (V*y) L ⟶ a ≐ zero)
    (bound : Γ ⊢[PRAAx] le a (B*quo F y)) :
    Γ ⊢[PRAAx] allowed F B L V y a := by
  ipra_rcases lt_or_le (V*y) L as short | enough with [early,bound]
  · exact .orI₁ (early.impE short)
  · exact .orI₂ (.andI enough bound)

theorem sum_le_of_skipped (f : PTm 2) (x F B L V p s t r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (rate : Γ ⊢[PRAAx] le (succ t) (pw p s))
    (early : Γ ⊢[PRAAx] skipped f x L V p s r)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      le (inst2 f (var 0) (Syn.shift x))
        (Syn.shift B * quo (Syn.shift F) (pw (Syn.shift p) (succ (Syn.shift s * var 0)))))) :
    Γ ⊢[PRAAx] le (t*L*ap2 (sumF f) r x) (succ t*B*(V*F)) := by
  refine sum_le f x F B L V p s t r hp rate ?_
  unfold skipped at early
  ipra_enter [hi]
  exact allowed_of_bound _ _ _ _ _ _ (early.allOpen.wk.impE hi) (rows.allOpen.wk.impE hi)

/-- No term needs to vanish if the initial power alone covers L. -/
theorem skipped_of_le (f : PTm 2) (x L V p s r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (start : Γ ⊢[PRAAx] le L (V*p)) :
    Γ ⊢[PRAAx] skipped f x L V p s r := by
  unfold skipped
  ipra_enter [_hi,small] with [hp,start]
  ipra_scope i sh Δ shifting [p,s,V]
  have low : Δ ⊢[PRAAx] le p' (pw p' (succ (s'*i))) := by
    ipra_rw [pw_succ]
    exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (pw_one_le hp _))
  exact lt_irrefl _ _ (le_trans small (le_trans start (mul_le_mul_left V' low)))

#print axioms sum_le_of_skipped
#print axioms skipped_of_le

#print axioms quotient_step
#print axioms sum_le

end LeanProofs.IPRA.Algebra.FiniteSeries.GeometricQuotientSum
