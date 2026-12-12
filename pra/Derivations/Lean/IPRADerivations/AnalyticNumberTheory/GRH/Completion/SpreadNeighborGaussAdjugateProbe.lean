import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussAdjugateEntry

/-! Install the adjugate rows in the actual probe program.
At q=3 the extra factor two inverts the polar factor two.
At larger conductors leave the doubled response unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborScalar (residue subst_residue)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Cofactor

def factor (q : PTm n) := sel (eqb q (num 3)) two one

def probe (A : System) (C : PTm 3) (M : PTm 1) : PTm 2 :=
  let x := var 1
  let q := inst1 A.q x
  word (matrix A C (inst1 M x) x) (inst1 A.d x) q (factor q) (var 0)

ipra_subst factor [sel]

theorem probe_at (A : System) (C : PTm 3) (M : PTm 1) (i x : PTm n) :
    let q := inst1 A.q x
    inst2 (probe A C M) i x =
      word (matrix A C (inst1 M x) x) (inst1 A.d x) q (factor q) i := by
  intro q
  change Syn.subst ![i,x] (probe A C M) = _
  simp only [probe,q,subst_word,subst_matrix,subst_inst1,subst_factor,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem length (A : System) (C : PTm 3) (M : PTm 1) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] lt (inst2 (probe A C M) i x) (A.size x) := by
  rw [probe_at]
  exact bounded _ _ _ _ _ hq

theorem response (A : System) (C : PTm 3) (M : PTm 1) (x i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (inst1 M x) (inst1 A.d x))
    (hi : Γ ⊢[PRAAx] lt i (inst1 M x)) (hj : Γ ⊢[PRAAx] lt j (inst1 M x))
    (g : Γ ⊢[PRAAx] good A C (inst1 M x) x) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] rem (Doubled.ordinary A (probe A C M) i j x) q ≐
      rem (factor q * eqb i j) q := by
  intro q
  unfold Doubled.ordinary
  rw [probe_at]
  exact answer _ _ _ _ _ _ _ hq dim hi hj g

def reply (A : System) (V : PTm 2) (m i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rem (Doubled.ordinary A V (Syn.shift i) (var 0) (Syn.shift x)) (inst1 A.q (Syn.shift x)) ≐
      rem (factor (inst1 A.q (Syn.shift x))*eqb (Syn.shift i) (var 0)) (inst1 A.q (Syn.shift x)))

def responses (A : System) (V : PTm 2) (m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (inst2 V (var 0) (Syn.shift x)) (A.size (Syn.shift x)) ⋏
      reply A V (Syn.shift m) (var 0) (Syn.shift x))

ipra_subst reply [subst_factor,Doubled.subst_ordinary,Syn.subst_shift,Syn.shift_subst]
ipra_subst responses [subst_reply,System.subst_size,Syn.subst_shift,Syn.shift_subst]

theorem read_row {A : System} {V : PTm 2} {m i x : PTm n}
    (h : Γ ⊢[PRAAx] responses A V m x) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (inst2 V i x) (A.size x) ⋏ reply A V m i x := by
  ipra_elim h at i with [hi] using [responses,subst_reply,System.subst_size]

theorem read_reply {A : System} {V : PTm 2} {m i j x : PTm n}
    (h : Γ ⊢[PRAAx] reply A V m i x) (hj : Γ ⊢[PRAAx] lt j m) :
    let q := inst1 A.q x
    Γ ⊢[PRAAx] rem (Doubled.ordinary A V i j x) q ≐ rem (factor q * eqb i j) q := by
  dsimp only
  ipra_elim h at j with [hj] using [reply,subst_factor,subst_inst1,Doubled.subst_ordinary]

theorem computed (A : System) (C : PTm 3) (M : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (dim : Γ ⊢[PRAAx] le (inst1 M x) (inst1 A.d x))
    (g : Γ ⊢[PRAAx] good A C (inst1 M x) x) :
    Γ ⊢[PRAAx] responses A (probe A C M) (inst1 M x) x := by
  unfold responses
  ipra_enter [hi] with [hq,dim,g] using [subst_inst1,System.subst_size,subst_good,subst_reply]
  refine .andI (length _ _ _ _ _ hq) ?_
  unfold reply
  ipra_enter [hj] with [hi,hq,dim,g] using [subst_factor,subst_inst1,subst_good,Doubled.subst_ordinary]
  exact response A C M _ _ _ hq dim hi hj g

theorem ordinary (A : System) (V : PTm 2) (m x : PTm n)
    (hq : Γ ⊢[PRAAx] le (two*two) (inst1 A.q x))
    (g : Γ ⊢[PRAAx] responses A V m x) :
    Γ ⊢[PRAAx] Doubled.inverse A V m x := by
  have e : Γ ⊢[PRAAx] factor (inst1 A.q x) ≐ one :=
    sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt (show Γ ⊢[PRAAx] lt (num 3) (inst1 A.q x)
      from by ipra_le! with [hq]))))
  unfold Doubled.inverse
  ipra_enter [hi] with [e,g] using [subst_factor,subst_inst1,System.subst_size,subst_responses,Doubled.subst_dual]
  have h := read_row g hi
  refine .andI h.andE₁ ?_
  have a := h.andE₂
  unfold Doubled.dual
  ipra_enter [hj] with [a,e] using [subst_factor,subst_inst1,subst_reply,Doubled.subst_ordinary]
  exact (read_reply a hj).eqTrans
    (congrAp2 remF ((congrMul e (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _))

#print axioms computed

end Cofactor

#print axioms Cofactor.ordinary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
