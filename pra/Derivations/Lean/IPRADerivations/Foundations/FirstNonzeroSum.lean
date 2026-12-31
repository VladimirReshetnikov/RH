import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.Search

/-! # A nonzero summand of a nonzero finite sum

A bounded search gives the first nonzero value of an arbitrary
natural-valued program when its sum is nonzero. The complementary
indicator counts zeros using the same equality test. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.Foundations.FirstNonzeroSum

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (eqK inst2_eqK)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mark (k : PTm n) := sg (eqb k zero)

ipra_subst mark [sg]

theorem mark_eq (k : PTm n) : Γ ⊢[PRAAx] mark k ≐ eqb k zero := by
  ipra_rcases eq_or_ne k zero as e | e
  · have h := eqb_of_eq e
    exact (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqTrans
      ((sg_succ zero).eqTrans h.eqSymm)
  · have h := eqb_of_ne e
    exact (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqTrans
      (sg_zero.eqTrans h.eqSymm)

def firstMiss (F : PTm 2) (M x : PTm n) := Search.mu (eqK F zero) M x

ipra_subst firstMiss [Search.mu]

theorem test_nonzero (F : PTm 2) (i x : PTm n) :
    inst2 (eqK F zero) i x = eqb (inst2 F i x) zero := by
  rw [inst2_eqK]
  simp only [inst2,PTm.subst_zero]

theorem found (F : PTm 2) (M x : PTm n)
    (h : Γ ⊢[PRAAx] neg (ap2 (sumF F) M x ≐ zero)) :
    Γ ⊢[PRAAx] lt (firstMiss F M x) M ⋏ neg (inst2 F (firstMiss F M x) x ≐ zero) := by
  have v := Search.search_spec (Γ := Γ) (f := eqK F zero) M (firstMiss F M x) x
  have hit : Γ ⊢[PRAAx] lt (firstMiss F M x) M := by
    refine .orE (lt_or_eq_of_le v.andE₁) Prf.hyp0 (.botE _ (h.wk.impE ?_))
    have stop : (firstMiss F M x ≐ M) :: Γ ⊢[PRAAx] firstMiss F M x ≐ M := Prf.hyp0
    apply sum_zero_of_bounded
    ipra_enter [hi] with [stop] using [subst_firstMiss]
    have a := Search.search_minimal (f := eqK F zero) (lt_congr (.eqRefl _) stop.eqSymm hi)
    rw [test_nonzero] at a
    ipra_rcases eq_or_ne (inst2 F (var 0) (Syn.shift x)) zero as e | e with [a]
    · exact e
    exact .botE _ (a.impE (eqb_of_ne e))
  have u := v.andE₂.andE₁.impE hit
  rw [test_nonzero] at u
  exact .andI hit (.impI (succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans u.wk)))

#print axioms mark_eq
#print axioms found

end LeanProofs.IPRA.Foundations.FirstNonzeroSum
