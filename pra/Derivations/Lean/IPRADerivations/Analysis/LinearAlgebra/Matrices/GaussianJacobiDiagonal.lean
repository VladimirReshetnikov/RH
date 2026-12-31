import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiProgress

/-! # Computing a near-diagonal Gram representative

The output matrix is accompanied by a coded chain of allowed operations.
The chain starts at the input and every nontrivial move is the optional
quarter turn followed by the computed normalized real rotation. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMatrixEnergy (total)
open GaussianRationalMetric (qnormSq squaredTolerance)
open RationalArgmin (rationalLE rationalEq subst_rationalLE)
open RationalJacobi (twice)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k Q i j : PTm n}

def nearColumn (U m k Q i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ neg (Syn.shift i ≐ var 0) ⟶
    rationalLE (weight (Syn.shift U) (Syn.shift m) (Syn.shift i) (var 0)) (threshold (Syn.shift Q)))

def nearDiagonal (U m k Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ nearColumn (Syn.shift U) (Syn.shift m)
    (Syn.shift k) (Syn.shift Q) (var 0))

ipra_subst nearColumn [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_weight,subst_threshold]
ipra_subst nearDiagonal [Syn.shift_subst,Syn.subst_shift,subst_nearColumn]

theorem nearDiagonal_of_finished (h : Γ ⊢[PRAAx] finished T m k Q) :
    Γ ⊢[PRAAx] nearDiagonal T m k Q := by
  unfold nearDiagonal
  ipra_enter [hi] with [h] using [subst_finished,subst_nearColumn]
  unfold nearColumn
  ipra_enter [hj,hne] with [hi,h] using [subst_finished,subst_rationalLE,subst_weight,subst_threshold]
  exact finished_at h hi hj hne

theorem nearDiagonal_at (h : Γ ⊢[PRAAx] nearDiagonal T m k Q)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (pairing T m i j)) (twice (squaredTolerance one Q)) := by
  have hcol : Γ ⊢[PRAAx] nearColumn T m k Q i := by
    ipra_elim h at i with [hi] using [nearDiagonal,subst_nearColumn]
  change Γ ⊢[PRAAx] rationalLE (weight T m i j) (threshold Q)
  ipra_elim hcol at j with [hj,hne] using [nearColumn,subst_rationalLE,subst_weight,subst_threshold]

def chain (R T U m k Q N : PTm n) :=
  (entry R zero ≐ T) ⋏ (entry R N ≐ U) ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶ legalMove (entry (Syn.shift R) (var 0))
      (entry (Syn.shift R) (succ (var 0))) (Syn.shift m) (Syn.shift k) (Syn.shift Q))

ipra_subst chain [Syn.shift_subst,Syn.subst_shift,subst_legalMove,subst_entry]

theorem iteration_chain (T m k N : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] chain (trajectory T m k Q N) T (iterate T m k Q N) m k Q N := by
  refine .andI (trajectory_start _ _ _ _ _) (.andI (trajectory_at _ _ _ _ (le_refl _)) ?_)
  ipra_enter [hj] with [hq] using [subst_legalMove,subst_entry,subst_trajectory]
  exact trajectory_move _ _ _ hq hj

def representative (T m k Q : PTm n) := iterate T m k Q (fuel T m k Q)

ipra_subst representative [subst_iterate,subst_fuel]

theorem representative_spec (T m k : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    let N := fuel T m k Q
    let U := representative T m k Q
    Γ ⊢[PRAAx] rationalEq (total U m k) (total T m k) ⋏
      nearDiagonal U m k Q ⋏ chain (trajectory T m k Q N) T U m k Q N := by
  have h := finished_of_fuel hq (le_refl (fuel T m k Q))
  exact .andI h.andE₁ (.andI (nearDiagonal_of_finished h.andE₂) (iteration_chain _ _ _ _ hq))

#print axioms subst_nearColumn
#print axioms subst_nearDiagonal
#print axioms subst_chain
#print axioms subst_representative
#print axioms nearDiagonal_of_finished
#print axioms nearDiagonal_at
#print axioms iteration_chain
#print axioms representative_spec

end LeanProofs.IPRA.Analysis.GaussianJacobi
