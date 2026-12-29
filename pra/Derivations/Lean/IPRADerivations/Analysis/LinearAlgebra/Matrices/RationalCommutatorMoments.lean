import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutatorPowers

/-! # Transfer of finite trace data to the tensor square

Matching the first N traces against powers of A suffices to match
the first N traces against powers of its commutator on matrices.
At depth k the induction retains all offsets i,j with i+k,j+k < N. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalAlgebra (multiply_congr)
open RationalCyclicAction (power subst_power power_zero)
open RationalDivision (subtract_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq subst_matTrace)
open RationalMatrixTranspose (transpose_congr_matEq)
open RationalKroneckerProduct (matKron_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X Y U V m N i j k : PTm n}

def sameMoments (A X U m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    moment (Syn.shift A) (Syn.shift X) (Syn.shift m) (var 0) ≐
    moment (Syn.shift A) (Syn.shift U) (Syn.shift m) (var 0))

private def row (A X Y U V m N k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0 + Syn.shift k) (Syn.shift N) ⟶
    mixed (Syn.shift A) (Syn.shift X) (Syn.shift Y) (Syn.shift m) (Syn.shift i) (var 0) (Syn.shift k) ≐
    mixed (Syn.shift A) (Syn.shift U) (Syn.shift V) (Syn.shift m) (Syn.shift i) (var 0) (Syn.shift k))

private def grid (A X Y U V m N k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (var 0 + Syn.shift k) (Syn.shift N) ⟶
    row (Syn.shift A) (Syn.shift X) (Syn.shift Y) (Syn.shift U) (Syn.shift V)
      (Syn.shift m) (Syn.shift N) (Syn.shift k) (var 0))

ipra_subst sameMoments [Syn.shift_subst,Syn.subst_shift,subst_moment]
ipra_subst row [Syn.shift_subst,Syn.subst_shift,subst_mixed]
ipra_subst grid [Syn.shift_subst,Syn.subst_shift,subst_row]

theorem sameMoments_at (h : Γ ⊢[PRAAx] sameMoments A X U m N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] moment A X m i ≐ moment A U m i := by
  ipra_elim h at i with [hi] using [sameMoments,subst_moment]

private theorem grid_at (h : Γ ⊢[PRAAx] grid A X Y U V m N k)
    (hi : Γ ⊢[PRAAx] lt (i+k) N) (hj : Γ ⊢[PRAAx] lt (j+k) N) :
    Γ ⊢[PRAAx] mixed A X Y m i j k ≐ mixed A U V m i j k := by
  ipra_elim h at i with [lt_of_le_of_lt (le_add_right _ _) hi,hi] using [grid,subst_row]
    at j with [lt_of_le_of_lt (le_add_right _ _) hj,hj] using [row,subst_mixed]

private theorem before (h : Γ ⊢[PRAAx] lt (i+succ k) N) : Γ ⊢[PRAAx] lt (i+k) N :=
  lt_of_le_of_lt (add_le_add_left _ (le_succ_self _)) h

private theorem advance (h : Γ ⊢[PRAAx] lt (i+succ k) N) : Γ ⊢[PRAAx] lt (succ i+k) N :=
  lt_congr ((add_succ _ _).eqTrans (succ_add _ _).eqSymm) (.eqRefl _) h

private theorem mixed_grid (k : PTm n) (x : Γ ⊢[PRAAx] sameMoments A X U m N)
    (y : Γ ⊢[PRAAx] sameMoments A Y V m N) :
    Γ ⊢[PRAAx] grid A X Y U V m N k := by
  ipra_binduct k using [subst_grid]
  · unfold grid row
    ipra_enter [hi,_bi,hj,_bj] with [x,y] using [subst_mixed,subst_sameMoments]
    exact (mixed_zero _ _ _ _ _ _).eqTrans
      ((multiply_congr (sameMoments_at x hi) (sameMoments_at y hj)).eqTrans
        (mixed_zero _ _ _ _ _ _).eqSymm)
  · ipra_step [ih] using [subst_grid]
    unfold grid row
    ipra_enter [_hi,bi,_hj,bj] with [ih] using [subst_mixed,subst_grid]
    exact (mixed_succ _ _ _ _ _ _ _).eqTrans
      ((subtract_congr (grid_at ih (advance bi) (before bj)) (grid_at ih (before bi) (advance bj))).eqTrans
        (mixed_succ _ _ _ _ _ _ _).eqSymm)

theorem mixed_origin (A X Y m k : PTm n) :
    Γ ⊢[PRAAx] mixed A X Y m zero zero k ≐ moment (commutator A m) (pair X Y m) (m*m) k := by
  dsimp only [mixed,shiftedPair,moment]
  ipra_rw [power_zero] using [subst_matTrace,subst_matMul,subst_pair]
  exact matTrace_congr_matEq (matMul_congr_left _ _ _ _
    (matKron_congr_matEq (matMul_id_right _ _ _) (transpose_congr_matEq (matMul_id_left _ _ _))))

theorem commutator_moments (x : Γ ⊢[PRAAx] sameMoments A X U m N)
    (y : Γ ⊢[PRAAx] sameMoments A Y V m N) :
    Γ ⊢[PRAAx] sameMoments (commutator A m) (pair X Y m) (pair U V m) (m*m) N := by
  unfold sameMoments
  ipra_enter [hk] with [x,y] using [subst_moment,subst_commutator,subst_pair,subst_sameMoments,PTm.subst_mul]
  ipra_scope k sh Δ
  have b := lt_congr (zero_add k).eqSymm (.eqRefl _) hk
  exact (mixed_origin _ _ _ _ k).eqSymm.eqTrans
    ((grid_at (mixed_grid k x y) b b).eqTrans (mixed_origin _ _ _ _ k))

#print axioms sameMoments_at
#print axioms mixed_origin
#print axioms commutator_moments

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
