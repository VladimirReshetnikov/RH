import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterSubgroupCheck
import IPRADerivations.Core.BinderTactics

/-! Transport subgroup laws through the actual stored update and
verify the fixed-body scan by quantifier-free induction. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScanInvariant

open_ipra
open RetainedCharacterSubgroupReturn (member productClosed quotientClosed product_at quotient_at)
open RetainedCharacterEnlargedSubgroup (unitSupported unit_supported_at enlargedBody enlargedData
  subst_enlargedData enlarged_body_at enlarged_bit_iff enlarged_member_iff)
open RetainedCharacterEnlargementClosure (subgroup subst_subgroup enlarged_subgroup)
open RetainedCharacterSubgroupScan (tableBody next subst_next next_at next_length table_member_range
  scan subst_scan scan_zero scan_succ_unit scan_succ_nonunit)
open RetainedCharacterSubgroupCheck (check subst_check subgroup_of_check check_of_subgroup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Membership is unchanged by encoding the checked enlargement in
the guarded finite sequence, including outside its width. -/
theorem next_member_iff (q u T a : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (member tableBody (next q u T) a)
      (member (enlargedBody tableBody) (enlargedData q u T) a) := by
  have decoded := enlarged_member_iff (Γ := Γ) tableBody q u T a
  have bit := enlarged_bit_iff (Γ := Γ) tableBody q u T a
  have w := next_length (Γ := Γ) q u T
  have body := enlarged_body_at (Γ := Γ) tableBody q u T a
  refine .iffI (.impI ?_) (.impI ?_)
  · have ha := lt_congr (.eqRefl a) w.wk (table_member_range (next q u T) a Prf.hyp0)
    have read := next_at q u T a ha
    exact body.wk.eqTrans (read.eqSymm.eqTrans Prf.hyp0)
  · have ha := decoded.wk.iffMp Prf.hyp0
    have read := next_at q u T a ha.andE₁
    exact read.eqTrans (bit.wk.iffMpr ha)

/-- A unit enlargement produces a valid subgroup in the same fixed
table representation used before the update. -/
theorem next_subgroup (q u T : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (h : Γ ⊢[PRAAx] subgroup tableBody q T) :
    Γ ⊢[PRAAx] subgroup tableBody q (next q u T) := by
  let E := enlargedBody tableBody
  have base : Γ ⊢[PRAAx] subgroup E q (enlargedData q u T) := enlarged_subgroup tableBody q u T hq hu h
  refine .andI ((next_member_iff q u T (rem one q)).iffMpr base.andE₁) (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [ha] with [base]
    exact unit_supported_at E _ _ (var 0) base.andE₂.andE₁ ((next_member_iff _ _ _ (var 0)).iffMp ha)
  · ipra_enter [pair] with [base]
    exact (next_member_iff _ _ _ (rem (var 1*var 0) _)).iffMpr
      (product_at E _ _ (var 1) (var 0) base.andE₂.andE₂.andE₁
        ((next_member_iff _ _ _ (var 1)).iffMp pair.andE₁)
        ((next_member_iff _ _ _ (var 0)).iffMp pair.andE₂))
  · ipra_enter [pair] with [base]
    exact (next_member_iff _ _ _ (var 0)).iffMpr
      (quotient_at E _ _ (var 1) (var 0) base.andE₂.andE₂.andE₂ pair.andE₁
        ((next_member_iff _ _ _ (var 1)).iffMp pair.andE₂.andE₁)
        ((next_member_iff _ _ _ (rem (var 1*var 0) _)).iffMp pair.andE₂.andE₂))

theorem check_next (q u T : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (h : Γ ⊢[PRAAx] check q T ≐ one) :
    Γ ⊢[PRAAx] check q (next q u T) ≐ one :=
  check_of_subgroup q (next q u T) (next_length q u T)
    (next_subgroup q u T hq hu (subgroup_of_check q T h).andE₂)

private theorem check_congr (q : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] check q A ≐ check q B := by
  ipra_congr (check (var 0) (var 1) : PTm 2) with [.eqRefl q,h] using [subst_check]

/-- The primitive recursion preserves the subgroup checker at each stage. -/
theorem scan_check (q T k : PTm n) (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] check q T ≐ one) :
    Γ ⊢[PRAAx] check q (scan q T k) ≐ one := by
  ipra_qfind_at k with (check (Syn.shift q) (scan (Syn.shift q) (Syn.shift T) (var 0)) ≐ one) [subst_check]
  · exact (check_congr q (scan_zero q T)).eqTrans h
  · ipra_step [ih] with [hq]
    refine .orE (eq_or_ne (gcd (var 0) (Syn.shift q)) one) ?_ ?_
    · ipra_branch hu with [hq, ih]
      exact (check_congr _ (scan_succ_unit _ _ (var 0) hu)).eqTrans (check_next _ (var 0) _ hq hu ih)
    · ipra_branch hnu with [ih]
      exact (check_congr _ (scan_succ_nonunit _ _ (var 0) hnu)).eqTrans ih

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterSubgroupScanInvariant
