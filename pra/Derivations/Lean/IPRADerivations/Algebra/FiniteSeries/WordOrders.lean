import IPRADerivations.Algebra.FiniteSeries.WeightedSupport
import IPRADerivations.Algebra.FiniteSeries.WordTable

/-! # Support and a common order of vanishing for every prefix of a family -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordOrders (f : PTm 2) (q F d U a m x : PTm n) :=
  let N := wordLength (Syn.shift d) (Syn.shift U)
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    jetSupport wordMask (pairT (Syn.shift d) (Syn.shift U)) (Syn.shift q) (Syn.shift F) N
      (inst2 f (var 0) (Syn.shift x)) ⋏
    jetVanish (Syn.shift q) (Syn.shift F) N (inst2 f (var 0) (Syn.shift x)) (Syn.shift a))
omit [Coefficients] in
ipra_subst wordOrders [subst_jetSupport,subst_jetVanish,subst_inst2,subst_wordLength,Syn.subst_shift,Syn.shift_subst]

theorem word_orders_at (f : PTm 2) (q F d U a m x i : PTm n)
    (rows : Γ ⊢[PRAAx] wordOrders f q F d U a m x) (hi : Γ ⊢[PRAAx] lt i m) :
    let N := wordLength d U
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F N (inst2 f i x) ⋏
      jetVanish q F N (inst2 f i x) a := by
  ipra_elim rows at i with [hi] using [wordOrders,subst_wordLength,subst_jetSupport,
    subst_jetVanish,subst_inst2]

theorem word_orders_prefix (f : PTm 2) (q F d U a m x W t : PTm n)
    (rows : Γ ⊢[PRAAx] wordOrders f q F d U a m x) (ht : Γ ⊢[PRAAx] le t m) :
    let N := wordLength d U
    let A := weightedSum f q F N t W x
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F N A ⋏ jetVanish q F N A a := by
  unfold wordOrders at rows
  refine Prf.andI (weighted_sum_support _ _ _ _ _ _ _ _ _ ?_) (weighted_sum_vanish _ _ _ _ _ _ _ _ ?_)
  · ipra_enter [hi] with [ht] using [subst_wordLength]
    exact (rows.allOpen.wk.impE (lt_of_lt_of_le hi ht)).andE₁
  · ipra_enter [hi] with [ht] using [subst_wordLength]
    exact (rows.allOpen.wk.impE (lt_of_lt_of_le hi ht)).andE₂

#print axioms word_orders_at
#print axioms word_orders_prefix

end LeanProofs.IPRA.Algebra.FiniteSeries
