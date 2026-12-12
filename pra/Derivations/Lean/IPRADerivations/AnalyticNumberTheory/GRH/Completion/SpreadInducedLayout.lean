import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBundleCompression
import IPRADerivations.Core.Descent

/-! Obtain the smaller translate table and its symmetry programs
directly from the full data. The programs s and r read the original
datum and the coordinate matrix out of a compressed request. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot)
open SpreadMatrixTrace (same row)
open SpreadGreedyStack (target subst_target)
open SpreadTranslateBundle (image)
open SpreadTranslatedTable (translate subst_translate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def layout (s r : PTm 1) (R L M d x y : PTm n) :=
  (inst1 s x ≐ y) ⋏ (inst1 r x ≐ R) ⋏ (target x ≐ L) ⋏ (target y ≐ M) ⋏ (fstT (sndT x) ≐ d)

ipra_subst layout

def index (s : PTm 1) (p : PTm 2) : PTm 2 :=
  inst2 p (var 0) (pairT (fstT (var 1)) (inst1 s (sndT (var 1))))

def operator (s r : PTm 1) (U : PTm 2) : PTm 2 :=
  let x := var 1
  let y := inst1 s x
  induced (inst1 r x) (inst2 U (var 0) y) (target x) (target y)

def compressed (s r : PTm 1) (S : PTm 3) : PTm 3 :=
  let x := sndT (var 2)
  let y := inst1 s x
  let M := target y
  scalarDot (inst1 r x) (translate S M (fstT (sndT x)) (fstT (var 2)) y) M (var 0) (var 1)

theorem index_at (s : PTm 1) (p : PTm 2) (x y g h : PTm n) (e : Γ ⊢[PRAAx] inst1 s x ≐ y) :
    Γ ⊢[PRAAx] inst2 (index s p) h (pairT g x) ≐ inst2 p h (pairT g y) := by
  change Γ ⊢[PRAAx] Syn.subst ![h,pairT g x] (index s p) ≐ _
  simp only [index,subst_inst2,subst_pairT,subst_fstT,subst_sndT,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair g x,snd_pair g x,e]

theorem operator_at (s r : PTm 1) (U : PTm 2) (R L M d x y g : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y) :
    Γ ⊢[PRAAx] inst2 (operator s r U) g x ≐ induced R (inst2 U g y) L M := by
  change Γ ⊢[PRAAx] Syn.subst ![g,x] (operator s r U) ≐ _
  simp only [operator,subst_induced,subst_inst1,subst_inst2,subst_target,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [e.andE₁,e.andE₂.andE₁,e.andE₂.andE₂.andE₁,e.andE₂.andE₂.andE₂.andE₁]
    using [subst_induced,subst_target]

theorem read (s r : PTm 1) (S : PTm 3) (R L M d x y g i j : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y) :
    Γ ⊢[PRAAx] inst3 (compressed s r S) i j (pairT g x) ≐
      scalarDot R (translate S M d g y) M i j := by
  ipra_eval [inst3,compressed,subst_scalarDot,subst_translate,subst_target]
  ipra_rw [e.andE₁,e.andE₂.andE₁,e.andE₂.andE₂.andE₂.andE₁,e.andE₂.andE₂.andE₂.andE₂]
    using [subst_scalarDot,subst_translate,subst_target]

theorem projected (s r : PTm 1) (S : PTm 3) (R G L M d x y : PTm n)
    (e : Γ ⊢[PRAAx] layout s r R L M d x y) :
    Γ ⊢[PRAAx] image (compressed s r S) S R G L M d x y := by
  unfold image
  ipra_enter [_hg] with [e] using [subst_layout]
  unfold same
  ipra_enter [hi] with [e] using [subst_layout,subst_translate,subst_rightMap]
  unfold row
  ipra_enter [hj] with [e,hi] using [subst_layout,subst_translate,subst_rightMap]
  exact (table_lookup (compressed s r S) _ _ _ _ _ hi hj).eqTrans
    ((read s r S _ _ _ _ _ _ _ _ _ e).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

#print axioms index_at
#print axioms operator_at
#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadInducedAction
