import IPRADerivations.Algebra.FiniteSeries.WordSupport
import IPRADerivations.Algebra.FiniteSeries.Order

/-! # From the minimum total degree to a truncation bound -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
variable [Coefficients]

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- All coefficients at valid positions below total degree r vanish. -/
def wordOrder (d U q F A r : PTm n) :=
  Fm.all (lt (var 0) (wordLength (Syn.shift d) (Syn.shift U)) ⟶
    inst2 wordMask (var 0) (pairT (Syn.shift d) (Syn.shift U)) ≐ zero ⟶
    lt (quo (var 0) (wordBlock (Syn.shift d) (Syn.shift U))) (Syn.shift r) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst wordOrder [Syn.subst_shift,Syn.shift_subst,subst_wordLength,subst_wordBlock,
  subst_inst2,subst_entry,subst_coeffZero,quo]

theorem word_order_at (d U q F A r i : PTm n)
    (ord : Γ ⊢[PRAAx] wordOrder d U q F A r)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U))
    (w : Γ ⊢[PRAAx] inst2 wordMask i (pairT d U) ≐ zero)
    (small : Γ ⊢[PRAAx] lt (quo i (wordBlock d U)) r) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim ord at i with [hi,w,small] using
    [wordOrder,subst_wordLength,subst_wordBlock,subst_entry,subst_coeffZero,subst_inst2,quo]

theorem word_order_vanish (d U q F A r : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (ord : Γ ⊢[PRAAx] wordOrder d U q F A r) :
    Γ ⊢[PRAAx] jetVanish q F (wordLength d U) A (wordBlock d U * r) := by
  unfold jetVanish
  ipra_enter [hi,low] with [supp,ord] using
    [subst_jetSupport,subst_wordOrder,subst_wordLength,subst_wordBlock]
  ipra_scope i sh Δ shifting [d,U]
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d' U')) zero) as [w,out] with [supp,ord,hi,low]
  · have small := Division.quo_lt_of_lt_mul (word_block_pos _ _) low
    exact word_order_at _ _ _ _ _ _ _ ord hi w small
  · exact jet_support_at _ _ _ _ _ _ _ supp hi out

omit [Coefficients] in
/-- Every sum of valid words within the total degree budget is retained. -/
theorem word_product_lt (d U e f k l : PTm n)
    (we : Γ ⊢[PRAAx] word d U e k) (wf : Γ ⊢[PRAAx] word d U f l)
    (h : Γ ⊢[PRAAx] le (k+l) d) :
    Γ ⊢[PRAAx] lt (wordIndex d U e k + wordIndex d U f l) (wordLength d U) :=
  lt_congr (word_index_add _ _ _ _ _ _).eqSymm (.eqRefl _) (word_index_lt _ _ _ _
    (word_add _ _ _ _ _ _ we wf h) h)

omit [Coefficients] in
theorem word_product_room (d U e f k l : PTm n)
    (h : Γ ⊢[PRAAx] lt (wordIndex d U e k + wordIndex d U f l) (wordLength d U)) :
    Γ ⊢[PRAAx] le (k+l) d :=
  word_index_room _ _ _ _ (lt_congr (word_index_add _ _ _ _ _ _) (.eqRefl _) h)

omit [Coefficients] in
/-- For series of minimum total degree two the outer sum through floor(d/2)
fits a clearing budget of d and covers all the retained positions. -/
theorem word_half_cutoff (d U : PTm n) :
    let m := quo d two
    Γ ⊢[PRAAx] le (m+m) d ⋏ le (wordLength d U) (wordBlock d U * two * succ m) := by
  intro m
  refine .andI (le_congr ?_ (.eqRefl _) (Division.mul_quo_le Common.two_pos)) ?_
  · ipra_ring
  · exact le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
      (mul_le_mul_left _ (Division.lt_mul_succ_quo Common.two_pos))

#print axioms word_order_at
#print axioms word_order_vanish
#print axioms word_product_lt
#print axioms word_product_room
#print axioms word_half_cutoff

end LeanProofs.IPRA.Algebra.FiniteSeries
