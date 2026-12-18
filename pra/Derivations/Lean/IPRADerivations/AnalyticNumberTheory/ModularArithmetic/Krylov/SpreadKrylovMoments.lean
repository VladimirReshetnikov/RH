import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovAdjoint

/-! Read the whole array of pairings from the moments of its
last row. The rows are in reverse order, so both indices increase
when moving one multiplication across the pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reverseRows (X : PTm 3) (A : PTm 2) (p N L z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    leftStep X A (Syn.shift p) (Syn.shift N) (Syn.shift z)
      (pairT (succ (var 0)) (Syn.shift z)) (pairT (var 0) (Syn.shift z)))

def columns (X : PTm 3) (v : PTm 2) (p N L z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L+Syn.shift L) ⟶
    rightStep X v (Syn.shift p) (Syn.shift N) (Syn.shift z)
      (pairT (var 0) (Syn.shift z)) (pairT (succ (var 0)) (Syn.shift z)))

def moments (A v c : PTm 2) (p N L z : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L+Syn.shift L) ⟶
    rem (dot A v (Syn.shift N) (pairT (Syn.shift L) (Syn.shift z)) (pairT (var 0) (Syn.shift z)))
        (Syn.shift p) ≐ rem (inst2 c (var 0) (Syn.shift z)) (Syn.shift p))

ipra_subst reverseRows [Syn.subst_shift,Syn.shift_subst]
ipra_subst columns [Syn.subst_shift,Syn.shift_subst]
ipra_subst moments [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem slide (X : PTm 3) (A v : PTm 2) (p N L z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] reverseRows X A p N L z) (hv : Γ ⊢[PRAAx] columns X v p N L z)
    (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j (L+L)) :
    Γ ⊢[PRAAx] rem (dot A v N (pairT i z) (pairT j z)) p ≐
      rem (dot A v N (pairT (succ i) z) (pairT (succ j) z)) p := by
  refine adjoint X A v _ _ z _ _ _ _ hp ?_ ?_
  · ipra_elim hA at i with [hi] using [reverseRows, subst_leftStep]
  · ipra_elim hv at j with [hj] using [columns, subst_rightStep]

theorem along (X : PTm 3) (A v : PTm 2) (p N L z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] reverseRows X A p N L z) (hv : Γ ⊢[PRAAx] columns X v p N L z)
    (hi : Γ ⊢[PRAAx] le i L) (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] rem (dot A v N (pairT i z) (pairT j z)) p ≐
      rem (dot A v N (pairT (monus L i+i) z) (pairT (monus L i+j) z)) p := by
  ipra_induct_upto (monus L i) using [subst_dot]
  · ipra_rw* [zero_add] using [subst_dot]
  · ipra_step [ih,ht] with [hp,hA,hv,hi,hj] using [subst_dot,subst_reverseRows,subst_columns]
    refine ih.eqTrans ?_
    ipra_rw* [succ_add] using [subst_dot]
    have e := eq_add_of_le hi
    exact slide X _ _ _ _ _ _ _ _ hp hA hv (by ipra_le! with [e,ht])
      (by ipra_le! with [e,ht,hj])

theorem read_at (X : PTm 3) (A v c : PTm 2) (p N L z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] le j L)
    (hA : Γ ⊢[PRAAx] reverseRows X A p N L z) (hv : Γ ⊢[PRAAx] columns X v p N L z)
    (hc : Γ ⊢[PRAAx] moments A v c p N L z)
    (hi : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] rem (dot A v N (pairT i z) (pairT j z)) p ≐
      rem (inst2 c (monus L i+j) z) p := by
  refine (along X _ _ _ _ _ _ _ _ hp hA hv hi hj).eqTrans ?_
  have e := (add_comm (Γ := Γ) (monus L i) i).eqTrans (eq_add_of_le hi).eqSymm
  have h : Γ ⊢[PRAAx] le (monus L i+j) (L+L) := by
    ipra_le! with [eq_add_of_le hi,hj]
  ipra_rw [e] using [subst_dot]
  ipra_elim hc at (monus L i+j) with [h] using [moments,subst_dot]

theorem read (X : PTm 3) (A v c : PTm 2) (p N L z j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] le j L)
    (hA : Γ ⊢[PRAAx] reverseRows X A p N L z) (hv : Γ ⊢[PRAAx] columns X v p N L z)
    (hc : Γ ⊢[PRAAx] moments A v c p N L z) :
    Γ ⊢[PRAAx] rowValues A v c p N L j z (succ L) := by
  unfold rowValues
  ipra_enter [hi] with [hp,hj,hA,hv,hc] using [subst_dot,subst_reverseRows,subst_columns,subst_moments]
  exact read_at X _ _ _ _ _ _ _ _ _ hp hj hA hv hc (Order.le_of_lt_succ hi)

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
