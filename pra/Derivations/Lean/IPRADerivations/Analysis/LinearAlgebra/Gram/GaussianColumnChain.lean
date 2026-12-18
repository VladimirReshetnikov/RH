import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnRate

/-! # Signed bounds through successive changes of coefficients

The width may change at each step. The matrices need agree only on
the columns and rows that enter the estimate. Use the Boolean test
for the squared lengths as the induction formula. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.GaussianColumnTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalArgmin (rationalLE_congr transitive)
open RationalLogarithmRate (scalar_ceiling paid under_weaken)
open RationalSupMetric (coordinate)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps column_caps_at columnCapsBit
  subst_columnCapsBit column_caps_of_bit column_caps_bit_of_caps)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C b k R S D m W : PTm n}

def same (A B b k : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  agrees (Syn.shift A) (Syn.shift B) (Syn.shift b) (var 0) (var 0))

ipra_subst same [Syn.subst_shift,Syn.shift_subst,subst_agrees]

theorem transfer (h : Γ ⊢[PRAAx] same A B b k)
    (v : Γ ⊢[PRAAx] columnCaps one B b k zero R) :
    Γ ⊢[PRAAx] columnCaps one A b k zero R := by
  unfold columnCaps
  ipra_enter [hj] with [v] using [subst_columnCaps]
  have e := h.allOpen.wk.impE hj
  exact rationalLE_congr (diagonal one zero e).eqSymm (.eqRefl _)
    (column_caps_at _ _ _ _ _ _ _ v hj)

def transition (A C S W R b D i : PTm n) :=
  same (entry A (succ i))
    (rightMap (entry A i) (entry C i) b (entry S i) (entry S (succ i))) b (entry S (succ i)) ⋏
  sizes (entry C i) (entry S i) (entry S (succ i)) (ceiling D (coordinate W i)) ⋏
  zle (charge (coordinate W i) (coordinate R i)) (coordinate R (succ i))

def chain (A C S W R b D m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  transition (Syn.shift A) (Syn.shift C) (Syn.shift S) (Syn.shift W)
    (Syn.shift R) (Syn.shift b) (Syn.shift D) (var 0))

def passes (A S R b D i : PTm n) :=
  columnCapsBit one (entry A i) b (entry S i) zero (ceiling D (coordinate R i))

@[simp] theorem subst_costAt {k : ℕ} (σ : Fin n → PTm k) (R i : PTm n) :
    ZT.subst σ (coordinate R i) = coordinate (Syn.subst σ R) (Syn.subst σ i) := by
  simp [coordinate, ZT.subst]

ipra_subst transition
ipra_subst chain [Syn.subst_shift,Syn.shift_subst]
ipra_subst passes

theorem through_chain (hd : Γ ⊢[PRAAx] le one D)
    (v : Γ ⊢[PRAAx] columnCaps one (entry A zero) b (entry S zero) zero (ceiling D (coordinate R zero)))
    (h : Γ ⊢[PRAAx] chain A C S W R b D m) :
    Γ ⊢[PRAAx] columnCaps one (entry A m) b (entry S m) zero (ceiling D (coordinate R m)) := by
  refine column_caps_of_bit _ _ _ _ _ _ (show Γ ⊢[PRAAx] passes A S R b D m ≐ one from ?_)
  ipra_qfind_upto m with (passes (Syn.shift A) (Syn.shift S) (Syn.shift R)
    (Syn.shift b) (Syn.shift D) (var 0) ≐ one) [subst_passes]
  · exact column_caps_bit_of_caps _ _ _ _ _ _ v
  · ipra_step [ih,hi] with [h,hd] using [subst_chain,subst_passes]
    ipra_specialize h at (var 0) as e with [hi] using [chain,subst_transition]
    unfold transition at e
    ipra_rcases e as ⟨entries,size,fit⟩
    refine column_caps_bit_of_caps _ _ _ _ _ _
      (transfer entries (columns_at_rate hd ?_ size fit))
    exact column_caps_of_bit _ _ _ _ _ _ ih

/-- A sampled table may use only an initial part of the final list.
Allow one last rounding tick when changing to the requested threshold. -/
theorem initial_columns {Y k : PTm n} {t : ZT n} (hd : Γ ⊢[PRAAx] le one D)
    (v : Γ ⊢[PRAAx] columnCaps one (entry A zero) b (entry S zero) zero (ceiling D (coordinate R zero)))
    (h : Γ ⊢[PRAAx] chain A C S W R b D m)
    (width : Γ ⊢[PRAAx] le k (entry S m)) (out : Γ ⊢[PRAAx] same Y (entry A m) b k)
    (fit : Γ ⊢[PRAAx] zle (coordinate R m + ZT.ofNat one) t) :
    Γ ⊢[PRAAx] columnCaps one Y b k zero (ceiling D t) := by
  have e := through_chain hd v h
  have cmp := scalar_ceiling hd (ceiling_spec (coordinate R m) hd).andE₂
    (under_weaken hd (paid D _ hd) fit)
  refine transfer out ?_
  unfold columnCaps
  ipra_enter [hj] with [e,cmp,width] using [subst_columnCaps,subst_entry,subst_ceiling]
  exact transitive (column_caps_at _ _ _ _ _ _ _ e (lt_of_lt_of_le hj width)) cmp

#print axioms initial_columns
#print axioms transfer
#print axioms through_chain

end LeanProofs.IPRA.Analysis.GaussianColumnTransfer
