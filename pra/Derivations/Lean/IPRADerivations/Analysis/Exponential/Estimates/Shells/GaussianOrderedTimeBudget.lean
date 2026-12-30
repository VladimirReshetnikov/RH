import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianNamedTimeRadius
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellBudget

/-! # Computing a lower bound for the time on a shell

Store the threshold R and rank N at the start of the parameter.
Below R the program needs only nonnegative observations. From R
onwards it uses the integer (2N+1)r and computes its own radius.
Only a lower bound on the real value with one unit of slack is
required there. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianOrderedTimeShell

open_ipra

open GaussianConstantName (constantF)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedPositiveExponentialOrder (positiveSamples realOrder)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianShellBudget (rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rank (x : PTm n) := fstT (sndT x)
def budget (r x : PTm n) :=
  monus one (monus (fstT x) r) * rate (rank x) r

def floorTerm : PTm 2 := budget (fstT (var 1)) (sndT (var 1))
def radius (f : PR 2) (t : PTm 2) := floorTerm + GaussianNameBounds.U f t

def slot (f : PR 2) (z r x : PTm n) : Fm PTm n :=
  pointCN f z ⋏ (positiveSamples f z ⋏
    (le (fstT x) r ⟶ realOrder constantF f (naturalPoint (succ (rate (rank x) r))) z))

ipra_subst rank
ipra_subst budget
ipra_subst slot

theorem radius_at (f : PR 2) (t : PTm 2) (j y : PTm n) :
    inst2 (radius f t) j y = inst2 floorTerm j y + GaussianNameBounds.U f (inst2 t j y) := by
  simp only [radius,inst2,PTm.subst_add,GaussianNameBounds.subst_U]

theorem floor_at (j r x : PTm n) :
    Γ ⊢[PRAAx] inst2 floorTerm j (pairT r x) ≐ budget r x := by
  simp only [floorTerm,inst2,subst_budget,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  ipra_congr_app budget [fst_pair r x,snd_pair r x]

theorem small (j r x : PTm n) (h : Γ ⊢[PRAAx] lt r (fstT x)) :
    Γ ⊢[PRAAx] inst2 floorTerm j (pairT r x) ≐ zero :=
  (floor_at j r x).eqTrans
    ((congrMul (Common.one_le_monus_of_lt _ _ h) (.eqRefl _)).eqTrans (zero_mul _))

theorem large (j r x : PTm n) (h : Γ ⊢[PRAAx] le (fstT x) r) :
    Γ ⊢[PRAAx] inst2 floorTerm j (pairT r x) ≐ rate (rank x) r :=
  (floor_at j r x).eqTrans
    ((congrMul (Common.monus_one_of_zero h) (.eqRefl _)).eqTrans (one_mul _))

theorem slot_input (f : PR 2) (t : PTm 2) (j r x : PTm n)
    (h : Γ ⊢[PRAAx] slot f (inst2 t j (pairT r x)) r x) :
    Γ ⊢[PRAAx] GaussianNamedTime.input f (inst2 (radius f t) j (pairT r x))
      (inst2 t j (pairT r x)) (inst2 floorTerm j (pairT r x)) := by
  rw [radius_at]
  refine GaussianNamedTime.input_of_order _ _ _ h.andE₁ h.andE₂.andE₁ ?_
  refine .orE (lt_or_le r (fstT x)) (.orI₁ (small _ _ _ Prf.hyp0)) (.orI₂ ?_)
  have e := (large (Γ := (le (fstT x) r) :: Γ) j r x Prf.hyp0).eqSymm
  ipra_eqSubsts (realOrder constantF f (naturalPoint (succ (var 0))) (var 1) : Fm PTm 2)
    with [e,.eqRefl (inst2 t j (pairT r x))] from (h.andE₂.andE₂.wk.impE Prf.hyp0)

#print axioms radius_at
#print axioms floor_at
#print axioms small
#print axioms large
#print axioms slot_input

end LeanProofs.IPRA.Analysis.GaussianOrderedTimeShell
