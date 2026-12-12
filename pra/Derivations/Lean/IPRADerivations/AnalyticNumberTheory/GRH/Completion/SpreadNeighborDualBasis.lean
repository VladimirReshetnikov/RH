import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceTable

/-! A modular right inverse V of the integral trace matrix gives
lifts of all residue columns. The inverse is tested once per basis
and is independent of the oriented mark. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDualBasis

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborIntegralBasis (Basis data subst_data shape traceRow)
open SpreadNeighborIntegral (column)
open SpreadNeighborTraceTable (gram trace)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborResidueMatrix (body_at linear subst_linear)
open SpreadNeighborLinear (contract exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (B : Basis) (V : PTm 2) (i f N D j y : PTm n) :=
  let x := pairT (Syn.shift N) (pairT (data (Syn.shift i) (Syn.shift f) (Syn.shift j) (Syn.shift y)) (Syn.shift y))
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 (contract (gram B) V) (var 0) x) (Syn.shift D) ≐
      rem (eqb (Syn.shift j) (var 0)) (Syn.shift D))

def inverse (B : Basis) (V : PTm 2) (i f N D y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    row B V (Syn.shift i) (Syn.shift f) (Syn.shift N) (Syn.shift D) (var 0) (Syn.shift y))

def lifted (V : PTm 2) (N D y X R t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    residue (cell (Syn.shift R) (var 0) (Syn.shift t)) (Syn.shift D) ≐
      linear V (Syn.shift N) (Syn.shift D) (pairT (var 0) (Syn.shift y)) (Syn.shift X) (Syn.shift t))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_data]
ipra_subst inverse [Syn.subst_shift,Syn.shift_subst,subst_row]
ipra_subst lifted [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_residue,subst_linear]

def component : PTm 2 :=
  residue (cell (fstT (var 1)) (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

theorem component_at (X t D j : PTm n) : Γ ⊢[PRAAx]
    inst2 component j (pairT X (pairT t D)) ≐ residue (cell X j t) D := by
  ipra_eval [component,subst_residue,subst_cell]

variable {B : Basis} {V : PTm 2} {i f N D j y X R t : PTm n}

theorem apply_row (X t : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] row B V i f N D j y) :
    Γ ⊢[PRAAx] rem (linear (contract (gram B) V) N D (pairT N (pairT (data i f j y) y)) X t) D ≐
      rem (residue (cell X j t) D) D := by
  refine .eqTrans ?_ (congrAp2 remF ((sum_delta component hj).eqTrans (component_at _ _ _ _)) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hD) ?_
  ipra_enter [ha] with [hD] using [subst_data]
  rw [inst2_dB]
  ipra_rw [body_at,fst_pair,snd_pair,component_at]
  have v := h.allOpen.wk.impE ha
  exact rem_mul_congr (Common.pos_of_one_le hD) v (.eqRefl _)

theorem dual (hD : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] shape B N D y)
    (v : Γ ⊢[PRAAx] inverse B V i f N D y) (r : Γ ⊢[PRAAx] lifted V N D y X R t)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (inst2 (traceRow B) j (data i f (column R y t) y)) D ≐
      rem (residue (cell X j t) D) D := by
  have h : Γ ⊢[PRAAx] row B V i f N D j y := by ipra_elim v at j with [hj] using [subst_row]
  refine (congrAp2 remF ((trace B _ _ _ _ _ _ _ _ hb).eqTrans ?_) (.eqRefl D)).eqTrans
    (apply_row X t hD hj h)
  refine exchange _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_linear,subst_data]
  exact (body_at _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (r.allOpen.wk.impE ha))

#print axioms dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborDualBasis
