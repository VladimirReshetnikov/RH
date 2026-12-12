import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalMap

/-! Programs for A = v eⱼᵗ and B = I + c eⱼᵗ, stored by columns
at the datum (p,i,x). The original row v is read at x. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalMatrix

open_ipra
open SpreadNeighborGenerator (position subst_position payload subst_payload)
open SpreadNeighborNormalRows (entry subst_entry correction subst_correction)
open SpreadNeighborMatrix (transpose transpose_at columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def marked (v : PTm 2) : PTm 2 :=
  inst2 v (var 0) (sndT (sndT (var 1)))

def axis (v : PTm 2) : PTm 2 :=
  eqb (position v (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))) (var 0)

def vector (v : PTm 2) : PTm 2 :=
  correction v (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def A (v : PTm 2) : PTm 2 :=
  inst2 (axis v) (fstT (var 1)) (sndT (var 1)) * inst2 (marked v) (var 0) (sndT (var 1))

def B (v : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  entry v (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0) (fstT (var 1))

theorem marked_at (v : PTm 2) (p i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (marked v) t (payload p i x) ≐ inst2 v t x := by
  ipra_eval [marked,payload]
  exact congrInst2 v (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))

theorem axis_at (v : PTm 2) (p i x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (axis v) k (payload p i x) ≐ eqb (position v p i x) k := by
  ipra_eval [axis,payload,subst_position]

theorem vector_at (v : PTm 2) (p i x t : PTm n) :
    Γ ⊢[PRAAx] inst2 (vector v) t (payload p i x) ≐ correction v p i x t := by
  ipra_eval [vector,payload,subst_correction]

theorem A_at (v : PTm 2) (t k z : PTm n) :
    Γ ⊢[PRAAx] inst2 (A v) t (pairT k z) ≐ inst2 (axis v) k z * inst2 (marked v) t z := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT k z] (A v) ≐ _
  simp only [A,subst_inst2,subst_fstT,subst_sndT,PTm.subst_mul,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair]

theorem B_at (v : PTm 2) (p i x t k : PTm n) :
    Γ ⊢[PRAAx] inst2 (B v) t (pairT k (payload p i x)) ≐ entry v p i x t k := by
  ipra_eval [B,payload,subst_entry]

theorem A_row (v : PTm 2) (p i x t k : PTm n) :
    Γ ⊢[PRAAx] inst2 (transpose (A v)) k (pairT t (payload p i x)) ≐
      eqb (position v p i x) k * inst2 v t x := by
  ipra_rw [transpose_at,A_at,axis_at,marked_at]

theorem B_row (v : PTm 2) (p i x t k : PTm n) :
    Γ ⊢[PRAAx] inst2 (transpose (B v)) k (pairT t (payload p i x)) ≐ entry v p i x t k := by
  ipra_rw [transpose_at,B_at]

theorem generated (v : PTm 2) (p i z : PTm n) :
    Γ ⊢[PRAAx] columns (A v) (marked v) (axis v) p i z z := by
  ipra_enter [hk]
  ipra_enter [ht]
  exact congrAp2 remF (A_at _ _ _ _) (.eqRefl _)

#print axioms A_row
#print axioms B_row
#print axioms generated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalMatrix
