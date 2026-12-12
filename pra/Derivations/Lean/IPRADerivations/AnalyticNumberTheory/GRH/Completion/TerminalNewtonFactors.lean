import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonConjugates

/-! Valuation data for the products of the first i factors
(T−αₜ), with root valuations Vₜ scaled by a common L!.
The sign of a coefficient does not affect its valuation.

At a step, the new coefficient at j+1 is the difference
of the old coefficient at j and αᵢ times the old one at
j+1. A nonzero result has valuation at least that of one
of the two nonzero inputs. If the second term is nonzero,
either its valuation is retained or the first term was
nonzero with valuation at most that of the second. These
are the two directions of the ultrametric inequality
needed below. A zero result is allowed in case of a tie. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalNewtonEnvelope (tail subst_tail)
open TerminalNewtonPrefix (sorted subst_sorted subst_val subst_sum subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Table where
  flag : PTm 2
  order : ZB

namespace Table

def present (R : Table) (i j y : PTm n) := le one (inst2 R.flag j (pairT i y))
def val (R : Table) (i j y : PTm n) := R.order.val j (pairT i y)

def unit (R : Table) (i y : PTm n) :=
  R.present i i y ⋏ ZT.eq (R.val i i y) (ZT.ofNat zero)

def constant (R : Table) (V : ZB) (i y : PTm n) :=
  R.present i zero y ⟶ R.present (succ i) zero y ⋏
    ZT.eq (R.val (succ i) zero y) (R.val i zero y+V.val i y)

def interior (R : Table) (V : ZB) (i j y : PTm n) :=
  let A := R.val i j y
  let B := R.val i (succ j) y+V.val i y
  let D := R.val (succ i) (succ j) y
  (R.present (succ i) (succ j) y ⟶
    (R.present i j y ⋏ zle A D) ⋎ (R.present i (succ j) y ⋏ zle B D)) ⋏
  (R.present i (succ j) y ⟶
    (R.present (succ i) (succ j) y ⋏ ZT.eq D B) ⋎ (R.present i j y ⋏ zle A B))

def product (R : Table) (V : ZB) (i y : PTm n) :=
  R.unit (succ i) y ⋏ R.constant V i y ⋏
    .all (lt (var 0) (Syn.shift i) ⟶ R.interior V (Syn.shift i) (var 0) (Syn.shift y))

def data (R : Table) (V : ZB) (m y : PTm n) :=
  sorted V m y ⋏ R.unit zero y ⋏
    .all (lt (var 0) (Syn.shift m) ⟶ R.product V (var 0) (Syn.shift y))

def bound (R : Table) (V : ZB) (i j y : PTm n) :=
  R.present i j y ⟶ zle (tail V i y j) (R.val i j y)

def sharp (R : Table) (V : ZB) (i j y : PTm n) :=
  R.present i j y ⋏ ZT.eq (R.val i j y) (tail V i y j)

def record (R : Table) (V : ZB) (i j y : PTm n) :=
  R.bound V i j y ⋏ (R.sharp V i j y ⋎
    (lt zero j ⋏ lt j i ⋏ zle (V.val (pred j) y) (V.val j y)))

ipra_subst present [subst_inst2]
ipra_subst val [TerminalNewtonPrefix.subst_val]
ipra_subst unit [subst_present,subst_val,ZT.subst_eq]
ipra_subst constant [subst_present,subst_val,ZT.subst_eq,TerminalNewtonPrefix.subst_val]
ipra_subst interior [subst_present,subst_val,ZT.subst_eq,TerminalNewtonPrefix.subst_val,subst_zle]
ipra_subst product [Syn.subst_shift,Syn.shift_subst,subst_unit,subst_constant,subst_interior]
ipra_subst data [Syn.subst_shift,Syn.shift_subst,subst_sorted,subst_unit,subst_product]
ipra_subst bound [subst_present,subst_val,subst_tail,subst_zle]
ipra_subst sharp [subst_present,subst_val,subst_tail,ZT.subst_eq]
ipra_subst record [subst_bound,subst_sharp,subst_zle,TerminalNewtonPrefix.subst_val,PTm.subst_pred]

theorem at_row (R : Table) (V : ZB) (m i y : PTm n)
    (d : Γ ⊢[PRAAx] R.data V m y) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] R.product V i y := by
  ipra_elim d.andE₂.andE₂ at i with [hi] using [subst_product]

theorem at_cell (R : Table) (V : ZB) (i j y : PTm n)
    (d : Γ ⊢[PRAAx] R.product V i y) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] R.interior V i j y := by
  ipra_elim d.andE₂.andE₂ at j with [hj] using [subst_interior]

theorem of_sharp (R : Table) (V : ZB) (i j y : PTm n)
    (eq : Γ ⊢[PRAAx] R.sharp V i j y) :
    Γ ⊢[PRAAx] R.record V i j y := by
  have order : Γ ⊢[PRAAx] zle (tail V i y j) (R.val i j y) := by
    ipra_zle 0 with ZT.toZ_eq eq.andE₂
  exact .andI (.impI order.wk) (.orI₁ eq)

theorem monic (R : Table) (V : ZB) (i y : PTm n)
    (u : Γ ⊢[PRAAx] R.unit i y) :
    Γ ⊢[PRAAx] R.record V i i y := by
  apply of_sharp
  refine .andI u.andE₁ (ZT.derive ?_)
  simp only [tail,ZT.toZ_sub,ZT.toZ_eq u.andE₂,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

theorem first (R : Table) (V : ZB) (i y : PTm n) (d : Γ ⊢[PRAAx] R.constant V i y)
    (old : Γ ⊢[PRAAx] R.record V i zero y) :
    Γ ⊢[PRAAx] R.record V (succ i) zero y := by
  ipra_cases old.andE₂ as [eq,no] with [d]
  · have a := d.impE eq.andE₁
    apply of_sharp
    refine .andI a.andE₁ (ZT.derive ?_)
    simp only [ZT.toZ_eq a.andE₂,ZT.toZ_add,ZT.toZ_eq eq.andE₂,tail,ZT.toZ_sub,ZB.toZ_sum_succ]
    ring
  · exact lt_irrefl zero _ no.andE₁

#print axioms first
#print axioms monic

end Table
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors
