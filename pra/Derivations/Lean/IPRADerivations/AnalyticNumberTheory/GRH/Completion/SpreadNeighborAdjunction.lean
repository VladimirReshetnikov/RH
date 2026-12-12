import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRebase

/-! Split-coordinate adjunction, including reduction modulo p².

The matrix B is stored by columns. For any two vectors u,w, the
pairing of u with B w equals the pairing of w with Bᵗu. If each
column of B is orthogonal to u modulo p², the same holds for any
image B w and for every representative of its residue class. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjunction

open_ipra
open SpreadNeighborKernel (dot subst_dot body body_at annihilates subst_annihilates)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborRebase (image input subst_input image_at)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborPlaces (multiple subst_multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (u B w : PTm 2) : PTm 3 :=
  inst2 u (var 0) (fstT (var 2)) *
    (inst2 B (var 0) (pairT (var 1) (fstT (sndT (var 2)))) *
      inst2 w (var 1) (sndT (sndT (var 2))))

def orthogonal (u B : PTm 2) (p i x z : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    annihilates B u (Syn.shift p) (Syn.shift i) (pairT (var 0) (Syn.shift z)) (Syn.shift x))

ipra_subst orthogonal [Syn.subst_shift,Syn.shift_subst,subst_annihilates]

theorem kernel_at (u B w : PTm 2) (j k x z y : PTm n) :
    Γ ⊢[PRAAx] inst3 (kernel u B w) j k (pairT x (pairT z y)) ≐
      inst2 u j x * (inst2 B j (pairT k z) * inst2 w k y) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,k,pairT x (pairT z y)] (kernel u B w) ≐ _
  simp only [kernel,subst_inst2,subst_pairT,subst_fstT,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_rw* [fst_pair,snd_pair]

theorem by_rows (u B w : PTm 2) (i x z y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (kernel u B w))) (succ i) (pairT (succ i) (pairT x (pairT z y))) ≐
      dot u (image (transpose B) w) i x (input i z y) := by
  apply sum_congr_bounded
  ipra_enter [hj] using [subst_input]
  ipra_rw [oB_at,body_at,image_at]
  apply sum_scale_bounded
  ipra_enter [hk]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,kernel_at,body_at,transpose_at]

theorem by_columns (u B w : PTm 2) (i x z y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (kernel u B w))) (succ i) (pairT (succ i) (pairT x (pairT z y))) ≐
      dot w (image B u) i y (input i z x) := by
  apply sum_congr_bounded
  ipra_enter [hk] using [subst_input]
  ipra_rw [pB_at,body_at,image_at]
  apply sum_scale_bounded
  ipra_enter [hj]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair,kernel_at,body_at]
  ipra_ring

theorem adjoint (u B w : PTm 2) (i x z y : PTm n) :
    Γ ⊢[PRAAx] dot u (image (transpose B) w) i x (input i z y) ≐
      dot w (image B u) i y (input i z x) :=
  (by_rows u B w i x z y).eqSymm.eqTrans
    ((fubini (kernel u B w) (succ i) (succ i) _).eqTrans (by_columns u B w i x z y))

theorem zero_image (u B w : PTm 2) (p i x z y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] orthogonal u B p i x z) :
    Γ ⊢[PRAAx] annihilates u (image (transpose B) w) p i x (input i z y) := by
  refine (congrAp2 remF (adjoint u B w i x z y) (.eqRefl _)).eqTrans ?_
  have e : Γ ⊢[PRAAx] ap2 (sumF zero) (succ i) zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [hk]
    simp only [inst2,ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  refine (rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le (two_square hp)) ?_).eqTrans
    ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_zero _))
  ipra_enter [hk] with [hp] using [subst_input]
  ipra_rw [body_at,image_at]
  have r := h.allOpen.wk.impE hk
  refine (rem_mul_congr (Common.pos_of_two_le (two_square hp)) (.eqRefl _)
    (r.eqTrans (rem_zero _).eqSymm)).eqTrans ?_
  simp only [inst2,ConciseIPRA.PTm.subst_zero]
  ipra_rw [mul_zero]

#print axioms adjoint
#print axioms zero_image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjunction
