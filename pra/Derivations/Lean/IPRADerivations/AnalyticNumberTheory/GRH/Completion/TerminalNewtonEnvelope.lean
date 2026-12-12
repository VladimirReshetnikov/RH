import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonRun

/-! The finite coefficient estimates used for Newton polygons.
Sort the local valuations in decreasing order and clear them
by L!. A coefficient that is zero imposes no lower bound.
At the two ends and at strict drops a nonzero coefficient must
achieve the sum of the remaining valuations. Intermediate ones
can be zero or have higher valuation because of cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PolynomialBisection (zle_congr)
open Products (fact)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open TerminalNewtonPrefix (sorted plateau subst_sorted subst_val subst_sum subst_zle)
open TerminalNewtonRun (flat subst_flat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ordinate (P p L k : PTm n) := ZT.ofNat (fact L)*value p (entry P k)
def tail (V : ZB) (m y k : PTm n) := V.sum m y-V.sum k y

def tight (V : ZB) (P p L m y k : PTm n) :=
  nonzero (entry P k) ⋏ ZT.eq (ordinate P p L k) (tail V m y k)

def lower (V : ZB) (P p L m y k : PTm n) :=
  nonzero (entry P k) ⟶ zle (tail V m y k) (ordinate P p L k)

def drops (V : ZB) (P p L m y k : PTm n) :=
  tight V P p L m y (succ k) ⋎ (lt (succ k) m ⋏ zle (V.val k y) (V.val (succ k) y))

def estimates (V : ZB) (P p L m y : PTm n) :=
  sorted V m y ⋏ tight V P p L m y zero ⋏
  .all (le (var 0) (Syn.shift m) ⟶
    lower V (Syn.shift P) (Syn.shift p) (Syn.shift L) (Syn.shift m) (Syn.shift y) (var 0) ⋏
    (lt (var 0) (Syn.shift m) ⟶
      drops V (Syn.shift P) (Syn.shift p) (Syn.shift L) (Syn.shift m) (Syn.shift y) (var 0)))

ipra_subst ordinate [fact,subst_entry,subst_value]
ipra_subst tail [subst_sum]
ipra_subst tight [subst_entry,subst_nonzero,subst_ordinate,subst_tail,ZT.subst_eq]
ipra_subst lower [subst_entry,subst_nonzero,subst_ordinate,subst_tail,subst_zle]
ipra_subst drops [subst_tight,subst_zle,subst_val]
ipra_subst estimates [Syn.subst_shift,Syn.shift_subst,subst_sorted,subst_tight,subst_lower,subst_drops]

theorem point (V : ZB) (P p L m y k : PTm n)
    (h : Γ ⊢[PRAAx] estimates V P p L m y) (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] lower V P p L m y k ⋏ (lt k m ⟶ drops V P p L m y k) := by
  have all := h.andE₂.andE₂
  ipra_specialize all at k as here with [hk] using [subst_lower,subst_drops]
  exact here

theorem leading (V : ZB) (P p L m y : PTm n) (h : Γ ⊢[PRAAx] estimates V P p L m y) :
    Γ ⊢[PRAAx] tight V P p L m y m := by
  ipra_cases (zero_or_succ m) as [hz,hs] with [h]
  · have a := h.andE₂.andE₁
    ipra_rw [hz] at a using [subst_tight]
    ipra_rw [hz] using [subst_tight]
    exact a
  · have before := Common.pred_lt hs
    have last := (point _ _ _ _ _ _ _ h (le_of_lt before)).andE₂.impE before
    unfold drops at last
    ipra_rw [← hs] at last using [subst_tight,subst_val,subst_zle]
    ipra_cases last as [ok,no]
    · exact ok
    · exact lt_irrefl m _ no.andE₁

theorem after_flat (V : ZB) (P p L m y j k : PTm n)
    (h : Γ ⊢[PRAAx] estimates V P p L m y) (hj : Γ ⊢[PRAAx] lt j k)
    (hk : Γ ⊢[PRAAx] le k m) (eq : Γ ⊢[PRAAx] flat V y j k) :
    Γ ⊢[PRAAx] tight V P p L m y k ⋎ (lt k m ⋏ zle (V.val j y) (V.val k y)) := by
  let t := j + monus k (succ j)
  have last : Γ ⊢[PRAAx] k ≐ succ t := (eq_add_of_le hj).eqTrans (by unfold t; ipra_ring)
  have ht : Γ ⊢[PRAAx] lt t k := le_congr (.eqRefl _) last.eqSymm (le_refl _)
  have hm := le_trans ht hk
  have same := plateau V m y j k t h.andE₁ (le_add_right _ _) ht hk eq
  have d := (point V P p L m y t h (le_of_lt hm)).andE₂.impE hm
  unfold drops at d
  ipra_rw [← last] at d using [subst_tight,subst_val,subst_zle]
  ipra_cases d as [yes,no] with [same]
  · exact .orI₁ yes
  · exact .orI₂ (.andI no.andE₁ (zle_congr (ZT.toZ_eq same) rfl no.andE₂))

#print axioms after_flat
#print axioms leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonEnvelope
