import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueSingular

/-! Count a line inside a finite kernel. The line program produces
a vector for each scalar, and an inverse recovers the scalar on
its image. No inverse condition off the image is required. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueInjection

open_ipra
open SpreadResidueKernel (spike spike_at spike_sum)
open SpreadResidueCount (count)
open SpreadResidueSingular (kernel rank_drop)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def embeds (p inv f : PTm 2) (q M x z a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    lt (inst2 p (var 0) (Syn.shift x)) (Syn.shift M) ⋏
    (inst2 inv (inst2 p (var 0) (Syn.shift x)) (Syn.shift x) ≐ var 0) ⋏
    le (Syn.shift a) (inst2 f (inst2 p (var 0) (Syn.shift x)) (Syn.shift z)))

ipra_subst embeds [Syn.subst_shift,Syn.shift_subst]

private def graph (p : PTm 2) : PTm 3 := eqb (inst2 p (var 0) (var 2)) (var 1)

private theorem graph_at (p : PTm 2) (i j x : PTm n) :
    inst3 (graph p) i j x = eqb (inst2 p i x) j := by
  change Syn.subst ![i,j,x] (graph p) = _
  simp only [graph,subst_eqb,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem rows (p inv f : PTm 2) (q M x z a : PTm n)
    (h : Γ ⊢[PRAAx] embeds p inv f q M x z a) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (graph p))) q (pairT M x) ≐ q := by
  refine Prf.eqTrans ?_ (sum_one_body q zero)
  apply sum_congr_bounded
  ipra_enter [hi]
  have r := h.allOpen.wk.impE hi
  rw [show ∀ (i x : PTm (n+1)), inst2 (one : PTm 2) i x = one by simp [inst2]]
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (spike_sum _ _ r.andE₁))
  apply sum_congr_bounded
  ipra_enter [_hj]
  rw [inst2_rowB,graph_at,spike_at]
  ipra_rw [fst_pair _ _,snd_pair _ _]

private theorem cell (p inv f : PTm 2) (q M x z a i j : PTm n)
    (h : Γ ⊢[PRAAx] embeds p inv f q M x z a) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] le (eqb (inst2 p i x) j*a) (eqb (inst2 inv j x) i*inst2 f j z) := by
  have e : Γ ⊢[PRAAx] lt (inst2 p i x) M ⋏ (inst2 inv (inst2 p i x) x ≐ i) ⋏
      le a (inst2 f (inst2 p i x) z) := by
    ipra_elim h at i with [hi] using [embeds]
  refine .orE (eq_or_ne (inst2 p i x) j) ?_ ?_
  · have r : (inst2 p i x ≐ j) :: Γ ⊢[PRAAx] inst2 p i x ≐ j := .hyp0
    ipra_rw [eqb_of_eq r,r.eqSymm,eqb_of_eq e.andE₂.andE₁.wk,one_mul _,one_mul _]
    exact e.andE₂.andE₂.wk
  · have r : neg (inst2 p i x ≐ j) :: Γ ⊢[PRAAx] neg (inst2 p i x ≐ j) := .hyp0
    ipra_rw [eqb_of_ne r,zero_mul _]
    exact zero_le _

private theorem column (p inv f : PTm 2) (q M x z a j : PTm n)
    (h : Γ ⊢[PRAAx] embeds p inv f q M x z a) :
    Γ ⊢[PRAAx] le (inst2 (pB (graph p)) j (pairT q x)*a) (inst2 f j z) := by
  ipra_rw [pB_at _ _ _ _]
  refine le_trans (b := ap2 (sumF (dB (var 1 : PTm 2))) q (pairT (inst2 inv j x) (inst2 f j z))) ?_ ?_
  · ipra_sum_lin on q [hi] with [h] using [subst_embeds]
    rw [inst2_colB,graph_at,inst2_dB]
    rw [show ∀ (i u : PTm (n+1)), inst2 (var 1 : PTm 2) i u = u by simp [inst2]]
    ipra_rw [fst_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _]
    exact cell p inv f _ _ _ _ _ _ _ h hi
  · refine .orE (lt_or_le (inst2 inv j x) q) ?_ ?_
    · have r : lt (inst2 inv j x) q :: Γ ⊢[PRAAx] lt (inst2 inv j x) q := .hyp0
      ipra_rw [sum_delta _ r]
      rw [show ∀ (i u : PTm n), inst2 (var 1 : PTm 2) i u = u by simp [inst2]]
      exact le_refl _
    · have r : le q (inst2 inv j x) :: Γ ⊢[PRAAx] le q (inst2 inv j x) := .hyp0
      ipra_rw [sum_delta_zero _ r]
      exact zero_le _

theorem count_lower (p inv f : PTm 2) (q M x z a : PTm n)
    (h : Γ ⊢[PRAAx] embeds p inv f q M x z a) :
    Γ ⊢[PRAAx] le (q*a) (ap2 (sumF f) M z) := by
  have e := (rows p inv f q M x z a h).eqSymm.eqTrans (fubini (graph p) q M x)
  refine le_congr (congrMul e.eqSymm (.eqRefl _)) (.eqRefl _) ?_
  ipra_sum_lin on M [_hj] with [h] using [subst_embeds]
  exact column p inv f _ _ _ _ _ _ h

#print axioms count_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueInjection
