import IPRADerivations.Algebra.FiniteSeries.PowerLeading

/-! # Top terms of products of polynomial jets

A jet *vanishes above* `d` when its entries past `d` are zero. For factors
vanishing above `a` and `b`, only the pair `(a, b)` contributes to the entry
`a + b` of the product (`jet_mul_top`), and the product vanishes above `a + b`
(`jet_mul_vanish_above`), as long as `a + b` is in range. This is the mirror of
`jet_mul_leading`, and tracks the top coefficients of the numerator and the
denominator in the binary Kummer recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The entries of `A` past `d` vanish. -/
def jetVanishAbove (q F N A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift d) (var 0) ⟶
    entry (Syn.shift A) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift F))
omit [Coefficients] in
ipra_subst jetVanishAbove [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_coeffZero]

theorem jet_vanish_above_at (q F N A d i : PTm n) (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A d)
    (hi : Γ ⊢[PRAAx] lt i N) (hd : Γ ⊢[PRAAx] lt d i) :
    Γ ⊢[PRAAx] entry A i ≐ coeffZero q F := by
  ipra_elim hA at i with [hi,hd] using [jetVanishAbove,subst_entry,subst_coeffZero]

omit [Coefficients] in
theorem lt_monus_of_add_lt {i j b : PTm n} (h : Γ ⊢[PRAAx] lt (j + b) i) :
    Γ ⊢[PRAAx] lt b (monus i j) := by
  have e := eq_add_of_le h
  have e2 : Γ ⊢[PRAAx] succ (j + b) + monus i (succ (j + b)) ≐ j + succ (b + monus i (succ (j + b))) := by
    ipra_ring
  have m : Γ ⊢[PRAAx] monus i j ≐ succ (b + monus i (succ (j + b))) :=
    (congrMonus (e.eqTrans e2) (.eqRefl j)).eqTrans (add_monus' _ _)
  exact lt_congr (.eqRefl _) m.eqSymm (Order.succ_le_succ (le_add_right _ _))

omit [Coefficients] in
theorem add_lt_add_of_lt {j a b : PTm n} (h : Γ ⊢[PRAAx] lt j a) : Γ ⊢[PRAAx] lt (j + b) (a + b) :=
  le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add h (le_refl b))

/-- Only the pair `(a, b)` contributes to the entry `a + b` of a product of jets vanishing above
`a` and `b`. -/
theorem jet_mul_top (q F R S N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a)
    (hB : Γ ⊢[PRAAx] jetVanishAbove q F N B b) (hi : Γ ⊢[PRAAx] lt (a+b) N) :
    Γ ⊢[PRAAx] entry (jetMul q F R S N A B) (a+b) ≐
      coeffMul q F R S (entry A a) (entry B b) := by
  refine (jet_mul_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ a hq (Common.lt_succ_of_le (le_add_right _ _)) ?_).eqTrans ?_
  · ipra_enter [hj,miss] with [hA,hB,hi] using [subst_crossData,subst_jetVanishAbove]
    ipra_scope j sh Δ shifting [a,b]
    have bound := Common.le_of_lt_succ hj
    refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
    ipra_cases (lt_or_le j a') as [early,late] with [hA,hB,hi,bound,miss]
    · have z := jet_vanish_above_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self _ _) hi)
        (lt_monus_of_add_lt (add_lt_add_of_lt early))
      exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)
    ipra_cases (lt_or_eq_of_le late) as [past,same] with [hA,hi,bound,miss]
    · have z := jet_vanish_above_at _ _ _ _ _ _ hA (lt_of_le_of_lt bound hi) past
      exact (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
    exact .botE _ (miss.impE same)
  · refine Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq)
    refine sum_congr _ _ (.eqRefl _) ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    exact mul_pair_congr _ _ _ _ (jet_entry _ _)
      ((jet_entry _ _).eqTrans (entry_congr (.eqRefl _) (add_monus' _ _)))

/-- A product of jets vanishing above `a` and `b` vanishes above `a + b`. -/
theorem jet_mul_vanish_above (q F R S N A B a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hA : Γ ⊢[PRAAx] jetVanishAbove q F N A a)
    (hB : Γ ⊢[PRAAx] jetVanishAbove q F N B b) :
    Γ ⊢[PRAAx] jetVanishAbove q F N (jetMul q F R S N A B) (a + b) := by
  unfold jetVanishAbove
  ipra_enter [hi,past] with [hq,hA,hB] using [subst_jetMul,subst_jetVanishAbove,subst_entry,subst_coeffZero]
  ipra_scope i sh Δ shifting [q,F,R,S,N,A,B,a,b]
  have slot : _ ⊢[PRAAx] lt a' (succ i) :=
    Common.lt_succ_of_le (le_trans (le_add_right a' b') (le_trans (le_succ_self _) past))
  refine (jet_mul_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ a' hq slot ?_).eqTrans ?_
  · ipra_enter [hj,miss] with [hA,hB,hi,past] using [subst_crossData,subst_jetVanishAbove]
    ipra_scope j sh Δ shifting [a',b',i]
    have bound := Common.le_of_lt_succ hj
    refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _)).eqTrans ?_
    ipra_cases (lt_or_le j a'') as [early,late] with [hA,hB,hi,bound,miss,past]
    · have z := jet_vanish_above_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self _ _) hi)
        (lt_monus_of_add_lt (le_trans (add_lt_add_of_lt early) (le_trans (le_succ_self _) past)))
      exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)
    ipra_cases (lt_or_eq_of_le late) as [beyond,same] with [hA,hi,bound,miss]
    · have z := jet_vanish_above_at _ _ _ _ _ _ hA (lt_of_le_of_lt bound hi) beyond
      exact (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
    exact .botE _ (miss.impE same)
  · have z := jet_vanish_above_at _ _ _ _ _ _ hB (lt_of_le_of_lt (Common.monus_le_self _ _) hi)
      (lt_monus_of_add_lt past)
    refine (sum_congr _ _ (.eqRefl _) ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) ((jet_entry _ _).eqTrans z)).eqTrans
        (empty_product _ _ _ _ _)))).eqTrans (empty_add_empty _ _)

#print axioms jet_mul_vanish_above
#print axioms jet_vanish_above_at
#print axioms jet_mul_top

end LeanProofs.IPRA.Algebra.FiniteSeries
