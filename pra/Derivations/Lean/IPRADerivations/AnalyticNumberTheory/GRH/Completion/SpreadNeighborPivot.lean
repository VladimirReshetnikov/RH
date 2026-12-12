import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalize
import IPRADerivations.Core.Search

/-! Scan the row backwards for the last nonzero residue. The
failure branch certifies divisibility of every entry, including
the end coordinate, with no existential choice of a pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPivot

open_ipra
open SpreadNeighborNormalize (pivot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (v : PTm 2) : PTm 2 :=
  eqb (rem (inst2 v (monus (fstT (var 1)) (var 0))
    (sndT (sndT (var 1)))) (fstT (sndT (var 1)))) zero

def scan (v : PTm 2) (p i x : PTm n) := Search.mu (test v) (succ i) (pairT i (pairT p x))

def index (v : PTm 2) (p i x : PTm n) := monus i (scan v p i x)

def silent (v : PTm 2) (p i x : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶ rem (inst2 v (var 0) (Syn.shift x)) (Syn.shift p) ≐ zero)

ipra_subst scan [Search.mu]
ipra_subst index [subst_scan]
ipra_subst silent [Syn.subst_shift,Syn.shift_subst]

theorem test_at (v : PTm 2) (p i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (test v) t (pairT i (pairT p x)) ≐
      eqb (rem (inst2 v (monus i t) x) p) zero := by
  ipra_eval [test]
  have e := congrInst2 v (congrMonus (fst_pair (Γ := Γ) i (pairT p x)) (.eqRefl t))
    ((congrSnd (snd_pair i (pairT p x))).eqTrans (snd_pair p x))
  have r := congrAp2 remF e (.eqRefl p)
  exact congrMonus (.eqRefl one) (congrAdd (congrMonus r (.eqRefl zero))
    (congrMonus (.eqRefl zero) r))

theorem earlier (v : PTm 2) (p i x t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) (before : Γ ⊢[PRAAx] lt (monus i t) (scan v p i x)) :
    Γ ⊢[PRAAx] rem (inst2 v t x) p ≐ zero := by
  have h := Search.search_minimal before
  have read := test_at (Γ := Γ) v p i x (monus i t)
  ipra_rw [Common.monus_monus_of_le (Order.le_of_lt_succ ht)] at read
  ipra_rcases eq_or_ne (rem (inst2 v t x) p) zero as ok | bad with [h,read]
  · exact ok
  exact .botE _ (h.impE (read.eqTrans (eqb_of_ne bad)))

private theorem reverse {i t k : PTm n} (ht : Γ ⊢[PRAAx] lt t (succ i))
    (hk : Γ ⊢[PRAAx] lt k (succ i)) (after : Γ ⊢[PRAAx] lt (monus i k) t) :
    Γ ⊢[PRAAx] lt (monus i t) k := by
  have e := eq_add_of_le (Order.le_of_lt_succ ht)
  have f := eq_add_of_le (Order.le_of_lt_succ hk)
  ipra_le! with [after,e,f]

theorem found (v : PTm 2) (p i x : PTm n)
    (hit : Γ ⊢[PRAAx] lt (scan v p i x) (succ i)) :
    Γ ⊢[PRAAx] pivot v p i (index v p i x) x := by
  refine .andI (Common.monus_le_self _ _) (.andI (.impI ?_) ?_)
  · have h := (Search.search_spec (Γ := Γ) (f := test v) (succ i) zero
      (pairT i (pairT p x))).andE₂.andE₁.impE hit
    exact succ_ne_zero ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans
      ((test_at v p i x (scan v p i x)).eqSymm.eqTrans h.wk))
  · ipra_enter [ht,after] with [hit] using [subst_index,subst_scan]
    exact earlier v _ _ _ _ ht (reverse ht hit after)

theorem missed (v : PTm 2) (p i x : PTm n)
    (miss : Γ ⊢[PRAAx] le (succ i) (scan v p i x)) :
    Γ ⊢[PRAAx] silent v p i x := by
  ipra_enter [ht] with [miss] using [subst_scan]
  exact earlier v _ _ _ _ ht (lt_of_le_of_lt (Common.monus_le_self _ _) miss)

#print axioms found
#print axioms missed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPivot
