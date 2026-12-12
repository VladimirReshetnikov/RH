import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNewtonInsert

/-! A single bounded induction on partial products proves the
coefficient inequalities and the sharp values at all strict drops.
The valuation order and the table of products need only be
checked through the given finite degree m. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors.Table

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open TerminalNewtonEnvelope (tail)
open TerminalNewtonPrefix (sorted subst_sorted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (R : Table) (V : ZB) (i y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ i)) ⟶ R.record V (Syn.shift i) (var 0) (Syn.shift y))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_record]

theorem member (R : Table) (V : ZB) (i j y : PTm n)
    (r : Γ ⊢[PRAAx] R.row V i y) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] R.record V i j y := by
  have bound : Γ ⊢[PRAAx] lt j (succ i) := Order.succ_le_succ hj
  ipra_elim r at j with [bound] using [row,subst_record]

theorem initial (R : Table) (V : ZB) (y : PTm n) (h : Γ ⊢[PRAAx] R.unit zero y) :
    Γ ⊢[PRAAx] R.row V zero y := by
  unfold row
  ipra_enter [hj] with [h] using [subst_unit]
  have hz := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hj) (zero_le _)
  ipra_rw [hz] using [subst_record]
  exact monic R V _ _ h

theorem update (R : Table) (V : ZB) (m i j y : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] le j (succ i))
    (ord : Γ ⊢[PRAAx] sorted V m y) (d : Γ ⊢[PRAAx] R.product V i y)
    (r : Γ ⊢[PRAAx] R.row V i y) :
    Γ ⊢[PRAAx] R.record V (succ i) j y := by
  ipra_cases (lt_or_le j (succ i)) as [below,last] with [hi,hj,ord,d,r]
  · have within : _ ⊢[PRAAx] le j i := (succ_monus_succ _ _).eqSymm.eqTrans below
    ipra_cases (zero_or_succ j) as [hz,hs] with [hi,within,ord,d,r]
    · ipra_rw [hz] using [subst_record]
      exact first R V i y d.andE₂.andE₁ (member R V i zero y r (zero_le _))
    · have hp := lt_of_lt_of_le (Common.pred_lt hs) within
      ipra_rw [hs] using [subst_record]
      exact advance R V m i (pred j) y ord hi hp (at_cell _ _ _ _ _ d hp)
        (member R V i (pred j) y r (le_of_lt hp)) (member R V i (succ (pred j)) y r hp)
  · ipra_rw [le_antisymm hj last] using [subst_record]
    exact monic R V _ _ d.andE₁

theorem grow (R : Table) (V : ZB) (m i y : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (d : Γ ⊢[PRAAx] R.data V m y) (r : Γ ⊢[PRAAx] R.row V i y) :
    Γ ⊢[PRAAx] R.row V (succ i) y := by
  unfold row
  ipra_enter [hj] with [hi,d,r] using [subst_data,subst_row]
  exact update R V _ _ _ _ hi ((succ_monus_succ _ _).eqSymm.eqTrans hj) d.andE₁
    (at_row _ _ _ _ _ d hi) r

private def orderSyntax (x y : ZT n) : BFm n := .le (x.pos+y.neg) (y.pos+x.neg)

private def recordSyntax (R : Table) (V : ZB) (i j y : PTm n) : BFm n :=
  let nz := BFm.le one (inst2 R.flag j (pairT i y))
  let c := R.val i j y
  let u := tail V i y j
  .and (.imp nz (orderSyntax u c))
    (.or (.and nz (.eq (c.pos+u.neg) (u.pos+c.neg)))
      (.and (.lt zero j) (.and (.lt j i) (orderSyntax (V.val (pred j) y) (V.val j y)))))

private def schema (R : Table) (V : ZB) (m i y : PTm n) : BFm n :=
  .imp (.le i m) (.all (succ i) (recordSyntax R V (Syn.shift i) (var 0) (Syn.shift y)))

private theorem schema_eq (R : Table) (V : ZB) (m i y : PTm n) :
    formula (schema R V m i y) = (le i m ⟶ R.row V i y) := rfl

theorem finalRow (R : Table) (V : ZB) (m y : PTm n)
    (d : Γ ⊢[PRAAx] R.data V m y) : Γ ⊢[PRAAx] R.row V m y := by
  let S := schema R V (Syn.shift m) (var 0) (Syn.shift y)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,Fm.subst_imp,subst_le,subst_row,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact .impI (initial R V y d.andE₂.andE₁.wk)
    · simp only [S,schema_eq,Fm.subst_imp,subst_le,subst_row,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [d] using [subst_data]
      ipra_enter [hi] with [ih,d]
      exact grow _ _ _ _ _ hi d (ih.impE (le_of_lt hi))
  ipra_elim all at m with [le_refl m] using [S,schema_eq,subst_row]

#print axioms finalRow

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNewtonFactors.Table
