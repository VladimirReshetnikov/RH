import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularKernel

/-! Combine the marked vector with all but the pivot column.
A square of size m+1 supplies exactly enough digits for this
record, independently of the matrix and vector programs. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov

variable {n : ℕ} {Γ : List (Fm PTm n)}

def witness (A : PTm 3) (v : PTm 2) (p N x t : PTm n) :=
  normal v p N x t ⋏ kernel A v p N x

def packed (A : PTm 3) (v : PTm 2) (p m x t a : PTm n) :=
  kept A p m x t * pw p (succ m) + mark v p (succ m) x t a

def base (p N : PTm n) := pw p (N*N)

ipra_subst witness
ipra_subst packed
ipra_subst base

theorem packed_lt (A : PTm 3) (v : PTm 2) (p m x t a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (packed A v p m x t a) (base p (succ m)) := by
  have small : Γ ⊢[PRAAx] lt (kept A p m x t) (pw p (succ m*m)) := below _ _ _ _ hp
  have digit : Γ ⊢[PRAAx] lt (mark v p (succ m) x t a) (pw p (succ m)) := below _ _ _ _ hp
  refine lt_congr (.eqRefl _) ?_ (Order.mul_add_lt_mul small digit)
  unfold base
  ipra_pow_eq

theorem read_packed (A : PTm 3) (v : PTm 2) (p m x t a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    let d := packed A v p m x t a
    let q := pw p (succ m)
    Γ ⊢[PRAAx] quo d q ≐ kept A p m x t ⋏ rem d q ≐ mark v p (succ m) x t a := by
  intro d q
  have pos := pw_one_le (le_trans Common.one_le_two hp) (succ m)
  exact div_mod_unique_at (Common.pos_of_one_le pos) (congrAdd (mul_comm _ _) (.eqRefl _)) (below _ _ _ _ hp)

theorem restore_matrix (A : PTm 3) (v : PTm 2) (p m x y t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] witness A v p (succ m) x t) (b : Γ ⊢[PRAAx] witness A v p (succ m) y t)
    (same : Γ ⊢[PRAAx] equalMod v p (succ m) x y)
    (e : Γ ⊢[PRAAx] kept A p m x t ≐ kept A p m y t) :
    Γ ⊢[PRAAx] sameMatrix A p (succ m) x y := by
  unfold sameMatrix equalMod
  ipra_enter [hi,hj] with [hp,a,b,same,e] using [subst_witness,subst_equalMod,subst_kept]
  ipra_rw [row_at,row_at] using [subst_inst2,subst_inst3]
  ipra_cases (lt_or_le (var 0) (Syn.shift (Syn.shift t))) as [early,notEarly] with [hp,a,b,same,e,hi,hj]
  · exact kept_before _ _ _ _ _ _ _ _ hp hi a.andE₁.andE₁ early e
  · ipra_cases (lt_or_eq_of_le notEarly) as [late,pivot] with [hp,a,b,same,e,hi,hj]
    · exact kept_after _ _ _ _ _ _ _ _ hp hi hj late e
    · have cell := recover_cell _ _ _ _ _ _ _ _ hp hi a.andE₁ b.andE₁ a.andE₂ b.andE₂ same e
      exact (congrAp2 remF (congrInst3 A (.eqRefl _) pivot.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
        (cell.eqTrans (congrAp2 remF (congrInst3 A (.eqRefl _) pivot (.eqRefl _)) (.eqRefl _)))

theorem unpack_matrix (A : PTm 3) (v : PTm 2) (p m x y t u a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a (pred p)) (hb : Γ ⊢[PRAAx] lt b (pred p))
    (hx : Γ ⊢[PRAAx] witness A v p (succ m) x t) (hy : Γ ⊢[PRAAx] witness A v p (succ m) y u)
    (e : Γ ⊢[PRAAx] packed A v p m x t a ≐ packed A v p m y u b) :
    Γ ⊢[PRAAx] a ≐ b ⋏ sameMatrix A p (succ m) x y := by
  have left := read_packed A v p m x t a hp
  have right := read_packed A v p m y u b hp
  have high := left.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans right.andE₁)
  have low := left.andE₂.eqSymm.eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans right.andE₂)
  ipra_rcases unmark _ _ _ _ _ _ _ _ _ hp ha hb hx.andE₁ hy.andE₁ low as ⟨pos,digit,same⟩
  ipra_rw [← pos] at high using [subst_kept]
  ipra_rw [← pos] at hy using [subst_witness]
  exact .andI digit (restore_matrix A v p m x y t hp hx hy same high)

#print axioms packed_lt
#print axioms unpack_matrix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
