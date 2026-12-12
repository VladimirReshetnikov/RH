import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxModulus

/-! Replace each trace equality by a congruence at the common
modulus. The number of failed tests is preserved for every word. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (value trace subst_trace)
open SpreadNeighborShellCheck (miss subst_miss rowTest matched trace_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def missAt (T V : PTm 2) (N R D w j x : PTm n) :=
  miss (rem (quadratic (trace T j x) N R D w) D) (rem (residue (inst2 V j x) D) D)

def residueBody (T V : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let a := fstT z
  let b := sndT z
  missAt T V (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (sndT (var 1))

def residueCost (T V : PTm 2) (M N R w x : PTm n) :=
  let D := modulus T V M N R x
  ap2 (sumF (residueBody T V)) M (pairT (pairT (pairT N R) (pairT D w)) x)

ipra_subst missAt [subst_miss,subst_trace,subst_quadratic,subst_residue]
ipra_subst residueCost [subst_modulus]

theorem residue_body_at (T V : PTm 2) (N R D w j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (residueBody T V) j (pairT (pairT (pairT N R) (pairT D w)) x) ≐
      missAt T V N R D w j x := by
  ipra_eval [residueBody,subst_missAt]

variable {T V : PTm 2} {M N j x : PTm n}

theorem congruent_at (R w : PTm n) (h : Γ ⊢[PRAAx] system T V M N x) (hj : Γ ⊢[PRAAx] lt j M)
    (e : Γ ⊢[PRAAx] value T j N (vector R N w) x ≐ inst2 V j x) :
    let D := modulus T V M N R x
    Γ ⊢[PRAAx] rem (quadratic (trace T j x) N R D w) D ≐ rem (residue (inst2 V j x) D) D := by
  intro D
  have hd : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two (le_add_right _ _)
  ipra_rw [← e] using [subst_residue]
  exact (quadratic_at R w (system_at h hj).andE₁ hd h.andE₁).andE₁.andE₂.eqSymm

theorem row_eq (R w : PTm n) (h : Γ ⊢[PRAAx] system T V M N x) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] rowTest T V j N (vector R N w) x ≐ missAt T V N R (modulus T V M N R x) w j x := by
  ipra_rcases eq_or_ne (value T j N (vector R N w) x) (inst2 V j x) as e | e with [h,hj]
  · exact (matched e).eqTrans (matched (congruent_at R w h hj e)).eqSymm
  · refine congrMonus (.eqRefl _) ((eqb_of_ne e).eqTrans (eqb_of_ne ?_).eqSymm)
    exact .impI (e.wk.impE (detected_at R w h.wk hj.wk Prf.hyp0))

theorem cost_eq (R w : PTm n) (h : Γ ⊢[PRAAx] system T V M N x) :
    Γ ⊢[PRAAx] cost T V M N R w x ≐ residueCost T V M N R w x := by
  unfold cost residueCost
  apply sum_congr_bounded
  ipra_enter [hj] with [h] using [subst_vector,subst_system,subst_modulus]
  exact (trace_at _ _ _ _ _ _).eqTrans
    ((row_eq _ _ h hj).eqTrans (residue_body_at _ _ _ _ _ _ _ _).eqSymm)

#print axioms cost_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
