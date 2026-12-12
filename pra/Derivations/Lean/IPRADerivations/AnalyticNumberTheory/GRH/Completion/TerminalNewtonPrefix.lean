import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonOrder
import IPRADerivations.Core.SpecializeTactic

/-! Bounds on a block of an ordered, signed list of local
valuations. Equality with the left value times the block size
forces every entry of the block to have this same value. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_refl zle_scale_cancel zle_antisym)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_val {k : ℕ} (σ : Fin n → PTm k) (V : ZB) (i x : PTm n) :
    ZT.subst σ (V.val i x) = V.val (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [ZB.val,ZT.subst,subst_inst2]

theorem subst_sum {k : ℕ} (σ : Fin n → PTm k) (V : ZB) (i x : PTm n) :
    ZT.subst σ (V.sum i x) = V.sum (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [ZB.sum,ZT.subst,subst_ap2]

theorem subst_zle {k : ℕ} (σ : Fin n → PTm k) (u v : ZT n) :
    (zle u v).subst σ = zle (u.subst σ) (v.subst σ) := by
  simp only [zle,subst_le,PTm.subst_add,ZT.subst]

def orderedAt (V : ZB) (m y j : PTm n) : Fm PTm n :=
  .all (le (Syn.shift j) (var 0) ⟶ lt (var 0) (Syn.shift m) ⟶
    zle (V.val (var 0) (Syn.shift y)) (V.val (Syn.shift j) (Syn.shift y)))

def sorted (V : ZB) (m y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ orderedAt V (Syn.shift m) (Syn.shift y) (var 0))

ipra_subst orderedAt [Syn.subst_shift,Syn.shift_subst,subst_zle,subst_val]
ipra_subst sorted [Syn.subst_shift,Syn.shift_subst,subst_orderedAt]

theorem compare (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] zle (V.val k y) (V.val j y) := by
  have hm := le_trans (Order.succ_le_succ hj) hk
  ipra_specialize ord at j as row with [hm] using [sorted,subst_orderedAt]
  ipra_specialize row at k as bound with [hj,hk] using [orderedAt,subst_zle,subst_val]
  exact bound

private theorem diagonal (V : ZB) (j k y : PTm n) (he : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] zle (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y) := by
  ipra_rw [he,monus_self k] using [subst_zle,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_sum,subst_val]
  change Γ ⊢[PRAAx] zle (V.sum k y-V.sum k y) (ZT.ofNat zero*V.val k y)
  ipra_zle 0

private theorem increase (V : ZB) (j k y : PTm n) (hj : Γ ⊢[PRAAx] le j k)
    (cmp : Γ ⊢[PRAAx] zle (V.val k y) (V.val j y))
    (h : Γ ⊢[PRAAx] zle (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y)) :
    Γ ⊢[PRAAx] zle (V.sum (succ k) y-V.sum j y) (ZT.ofNat (monus (succ k) j)*V.val j y) := by
  ipra_zle [ZB.toZ_sum_succ] zsl h + zsl cmp with
    ZT.toZ Γ (V.val j y)*natEq (Common.monus_succ_of_le hj)

private def fromLeft (V : ZB) (y j k : PTm n) :=
  le j k ⟶ zle (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y)

ipra_subst fromLeft [subst_zle,subst_sum,subst_val,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat]

theorem block (V : ZB) (m y j k : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j k)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] zle (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y) := by
  suffices h : Γ ⊢[PRAAx] fromLeft V y j k from h.impE hj
  ipra_induct_upto k (by exact ⟨trivial,trivial⟩) using [subst_fromLeft]
  · exact .impI (diagonal V j zero y (le_antisymm Prf.hyp0 (zero_le _)))
  · ipra_step [ih,hi] with [ord,hk] using [subst_fromLeft,subst_sorted]
    ipra_scope i sh Δ shifting [m,y,j]
    refine .impI ?_
    have hl : (le j' (succ i) :: Δ) ⊢[PRAAx] le j' (succ i) := Prf.hyp0
    ipra_cases (lt_or_le i j') as [last,more] with [hl]
    · exact diagonal V j' (succ i) y' (le_antisymm hl last)
    · exact increase V j' i y' more (compare V m' y' j' i ord.wk.wk more (le_trans hi.wk.wk hk.wk.wk))
        (ih.wk.wk.impE more)

theorem plateau (V : ZB) (m y j k t : PTm n)
    (ord : Γ ⊢[PRAAx] sorted V m y) (hj : Γ ⊢[PRAAx] le j t)
    (ht : Γ ⊢[PRAAx] lt t k) (hk : Γ ⊢[PRAAx] le k m)
    (eq : Γ ⊢[PRAAx] ZT.eq (V.sum k y-V.sum j y) (ZT.ofNat (monus k j)*V.val j y)) :
    Γ ⊢[PRAAx] ZT.eq (V.val t y) (V.val j y) := by
  have left := block _ _ _ _ _ ord hj (le_trans (le_of_lt ht) hk)
  have right := block _ _ _ _ _ ord (le_of_lt ht) hk
  have hk' := le_trans hj (le_of_lt ht)
  have split : Γ ⊢[PRAAx] monus k j ≐ monus t j + monus k t := by
    ipra_lc natEq (eq_add_of_le (le_of_lt ht)) + natEq (eq_add_of_le hj) - natEq (eq_add_of_le hk')
  refine zle_antisym (compare _ _ _ _ _ ord hj (le_trans ht hk)) ?_
  apply zle_scale_cancel (Common.one_le_monus_of_lt _ _ ht)
  ipra_zle zsl left + zsl right with ZT.toZ_eq eq + ZT.toZ Γ (V.val j y)*natEq split

#print axioms plateau

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonPrefix
