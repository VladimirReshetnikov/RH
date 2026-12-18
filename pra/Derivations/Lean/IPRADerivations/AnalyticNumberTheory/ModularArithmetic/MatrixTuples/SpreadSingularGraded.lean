import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPairing

/-! # Trace pairings on graded matrix tuples

A product of two strictly increasing matrices has no first-step
entries. A matrix supported on the opposite first step therefore
pairs to zero with this product and with the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {p N s a b x y z l i j : PTm n}

def increasing (L : PTm 2) (p N s z x : PTm n) :=
  let p' := Syn.shift (Syn.shift (Syn.shift p))
  let d := Syn.shift (Syn.shift (Syn.shift N))
  let f := Syn.shift (Syn.shift (Syn.shift s))
  let w := Syn.shift (Syn.shift (Syn.shift x))
  let u := Syn.shift (Syn.shift (Syn.shift z))
  Fm.all (Fm.all (Fm.all (lt (var 2) f ⟶ lt (var 1) d ⟶ lt (var 0) d ⟶
    le (inst2 L (var 0) u) (inst2 L (var 1) u) ⟶
    cell p' d w (var 2) (var 1) (var 0) ≐ zero)))

def backStep (L : PTm 2) (p N s z b : PTm n) :=
  let p' := Syn.shift (Syn.shift (Syn.shift p))
  let d := Syn.shift (Syn.shift (Syn.shift N))
  let f := Syn.shift (Syn.shift (Syn.shift s))
  let w := Syn.shift (Syn.shift (Syn.shift b))
  let u := Syn.shift (Syn.shift (Syn.shift z))
  Fm.all (Fm.all (Fm.all (lt (var 2) f ⟶ lt (var 1) d ⟶ lt (var 0) d ⟶
    (cell p' d w (var 2) (var 1) (var 0) ≐ zero) ⋎
    (inst2 L (var 1) u ≐ succ (inst2 L (var 0) u)))))

ipra_subst increasing [Syn.subst_shift,Syn.shift_subst,subst_cell]
ipra_subst backStep [Syn.subst_shift,Syn.shift_subst,subst_cell]

theorem increasing_at (a : Γ ⊢[PRAAx] increasing L p N s z x)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] le (inst2 L j z) (inst2 L i z)) :
    Γ ⊢[PRAAx] cell p N x l i j ≐ zero := by
  ipra_elims a at [l,i,j] with [hl,hi,hj,e] using [increasing,subst_cell]

theorem backStep_at (u : Γ ⊢[PRAAx] backStep L p N s z b)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] (cell p N b l i j ≐ zero) ⋎ (inst2 L i z ≐ succ (inst2 L j z)) := by
  ipra_elims u at [l,i,j] with [hl,hi,hj] using [backStep,subst_cell]

theorem product_no_step (hp : Γ ⊢[PRAAx] le two p)
    (u : Γ ⊢[PRAAx] increasing L p N s z x) (v : Γ ⊢[PRAAx] increasing L p N s z y)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] inst2 L j z ≐ succ (inst2 L i z)) :
    Γ ⊢[PRAAx] cell p N (product p N s x y) l i j ≐ zero := by
  refine (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  refine (congrAp2 remF (sum_zero_of_bounded factorBody _ _ ?_) (.eqRefl _)).eqTrans (rem_zero _)
  ipra_enter [ht] with [hp,u,v,hl,hi,hj,e] using [subst_rowData,subst_column,subst_increasing]
  refine (factor_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [column_digit _ _ _ _ _ _ hp ht]
  ipra_cases (lt_or_le (inst2 L (Syn.shift i) (Syn.shift z)) (inst2 L (var 0) (Syn.shift z)))
    as [up,down] with [u,v,hl,hi,hj,e,ht]
  · exact (congrMul (.eqRefl _) (increasing_at v hl ht hj (le_congr e.eqSymm (.eqRefl _) up))).eqTrans
      (mul_zero _)
  exact (congrMul (increasing_at u hl hi ht down) (.eqRefl _)).eqTrans (zero_mul _)

def disjointTrace (p N s a b : PTm n) :=
  let p' := Syn.shift (Syn.shift (Syn.shift p))
  let d := Syn.shift (Syn.shift (Syn.shift N))
  let f := Syn.shift (Syn.shift (Syn.shift s))
  let x := Syn.shift (Syn.shift (Syn.shift a))
  let y := Syn.shift (Syn.shift (Syn.shift b))
  Fm.all (Fm.all (Fm.all (lt (var 2) f ⟶ lt (var 1) d ⟶ lt (var 0) d ⟶
    cell p' d x (var 2) (var 1) (var 0) * cell p' d y (var 2) (var 0) (var 1) ≐ zero)))

ipra_subst disjointTrace [Syn.subst_shift,Syn.shift_subst,subst_cell]

theorem trace_of_disjoint (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] disjointTrace p N s a b) :
    Γ ⊢[PRAAx] tracePair p N s a b ≐ zero := by
  refine (congrAp2 remF (sum_zero_of_bounded traceBody _ _ ?_) (.eqRefl _)).eqTrans (rem_zero _)
  ipra_enter [hl] with [hp,h] using [subst_product,subst_disjointTrace]
  refine (trace_at _ _ _ _).eqTrans (sum_zero_of_bounded diagonalEntry _ _ ?_)
  ipra_enter [hi] with [hp,h,hl] using [subst_product,subst_args,subst_disjointTrace]
  refine (diagonal_at _ _ _ _ _).eqTrans ((product_cell _ _ _ _ _ _ _ _ hp hl hi hi).eqTrans ?_)
  refine (congrAp2 remF (sum_zero_of_bounded factorBody _ _ ?_) (.eqRefl _)).eqTrans (rem_zero _)
  ipra_enter [hj] with [hp,h,hl,hi] using [subst_rowData,subst_column,subst_disjointTrace]
  refine (factor_at _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [column_digit _ _ _ _ _ _ hp hj]
  ipra_elims h at [var 2,var 1,var 0] with [hl,hi,hj] using [disjointTrace,subst_cell]

theorem backStep_product (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] backStep L p N s z b)
    (u : Γ ⊢[PRAAx] increasing L p N s z x) (v : Γ ⊢[PRAAx] increasing L p N s z y) :
    Γ ⊢[PRAAx] tracePair p N s b (product p N s x y) ≐ zero := by
  apply trace_of_disjoint hp
  dsimp only [disjointTrace]
  ipra_enter [] with [hp,h,u,v] using [subst_product,subst_backStep,subst_increasing]
  ipra_enter [] with [hp,h,u,v] using [subst_product,subst_backStep,subst_increasing]
  ipra_enter [hl,hi,hj] with [hp,h,u,v] using [subst_product,subst_backStep,subst_increasing]
  ipra_cases (backStep_at h hl hi hj) as [blank,edge] with [hp,u,v,hl,hi,hj]
  · exact (congrMul blank (.eqRefl _)).eqTrans (zero_mul _)
  exact (congrMul (.eqRefl _) (product_no_step hp u v hl hj hi edge)).eqTrans (mul_zero _)

private theorem backStep_term (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] backStep L p N s z b)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N b l i j * cell p N (identity p N s) l j i ≐ zero := by
  ipra_cases (backStep_at h hl hi hj) as [blank,edge] with [hp,hl,hi,hj]
  · exact (congrMul blank (.eqRefl _)).eqTrans (zero_mul _)
  have ltji := lt_congr (.eqRefl (inst2 L j z)) edge.eqSymm (le_refl _)
  refine (congrMul (.eqRefl _) ((identity_cell _ _ _ _ _ _ hp hl hj hi).eqTrans (eqb_of_ne ?_))).eqTrans
    (mul_zero _)
  exact .impI ((Common.ne_of_lt ltji).wk.impE (congrInst2 L .hyp0 (.eqRefl _)))

theorem backStep_identity (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] backStep L p N s z b) :
    Γ ⊢[PRAAx] tracePair p N s b (identity p N s) ≐ zero := by
  apply trace_of_disjoint hp
  dsimp only [disjointTrace]
  ipra_enter [] with [hp,h] using [subst_identity,subst_backStep]
  ipra_enter [] with [hp,h] using [subst_identity,subst_backStep]
  ipra_enter [hl,hi,hj] with [hp,h] using [subst_identity,subst_backStep]
  exact backStep_term hp h hl hi hj

#print axioms product_no_step
#print axioms trace_of_disjoint
#print axioms backStep_product
#print axioms backStep_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
