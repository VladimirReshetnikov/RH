import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Grid

/-!
# Decreasing the last Gauss index at an arbitrary node

The extra r units of slope account for the preceding divisions.
Whenever the weighted evaluation exceeds the current minimum, the
weighted minimum of the quotient does not increase and its last
minimizing index decreases strictly.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicMatrix
open PrimePowerGauss (denom subst_denom denom_pos)
open RationalCyclotomicLattice (localValue subst_localValue)
open RationalMatrixAlgebra
open RationalMatrixHorner (input input_at deflate_terminal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h N X k r i : PTm n}

def row : PTm 2 := entry (sndT (var 1)) (var 0)

theorem row_at (X r i : PTm n) : Γ ⊢[PRAAx] read row X r i ≐ entry X i := by
  ipra_eval [CyclotomicMatrix.read,row,subst_entry]

def base (p U m H h X r : PTm n) := pairT r (source p U m H h X)
ipra_subst base [subst_source]

def minimum (p U m H h N X r : PTm n) :=
  valMinOver (weights row) N (base p U m H h X r)
ipra_subst minimum [subst_valMinOver,subst_base]

def index (p U m H h N X r : PTm n) :=
  valArgminLast (weights row) N (base p U m H h X r)
ipra_subst index [subst_valArgminLast,subst_base]

def score (p U m H h N X r i : PTm n) :=
  weighted (localValue p U m H (value p U m H h N X i)) r (denom p h)
ipra_subst score [subst_weighted,subst_localValue,subst_value,subst_denom]

private theorem start (X N : PTm n) : Γ ⊢[PRAAx] initial input row X X N := by
  unfold initial
  ipra_enter [hi] using [subst_inst2,subst_read]
  exact (row_at _ _ _).eqTrans (input_at _ _).eqSymm

theorem initial_bounds (p U m H h X : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] valLE (minimum p U m H h N X zero)
      (gauss input p U m H X N one (denom p h)) ⋏
      le (index p U m H h N X zero) (last input p U m H X N h) := by
  have s := seed_of_initial p U m H h (start (Γ := Γ) X N)
  exact .andI (NewtonDeflation.seed_min s).andE₁ (NewtonDeflation.seed_index hN s)

private theorem weight_at (p U m H h X r i : PTm n) {j : PTm n} (e : Γ ⊢[PRAAx] r+i ≐ j) :
    Γ ⊢[PRAAx] valEq (weighted (localValue p U m H (entry X i)) j (denom p h))
      (inst2 (weights row) i (base p U m H h X r)) := by
  refine valEq_symm (valEq_trans (valEq_of_eq (weights_at _ _ _ _ _ _ _ _ _)) ?_)
  ipra_rw [row_at,e] using [subst_valEq,subst_weighted,subst_localValue]
  exact valEq_refl _

private theorem remainder (i r : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx] valLE (valMin (inst2 (weights row) zero (base p U m H h Y (succ r)))
      (score p U m H h N X r i)) (inst2 (weights row) zero (base p U m H h X r)) := by
  have a := compare_synthetic s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₁ (constant_term i s)
  have b := add_weight r (denom_pos h s.andE₁.andE₁) a.andE₁
  refine valLE_congr (valMin_congr (weight_at _ _ _ _ _ _ _ _ (add_zero _)) (valEq_refl _))
    (weight_at _ _ _ _ _ _ _ _ (add_zero _)) ?_
  exact valLE_trans (valMin_comm _ _).andE₁ b

private theorem terminal (i r : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx] valIsInf (inst2 (weights row) (pred N) (base p U m H h Y (succ r))) := by
  refine terminal_at _ s.andE₁ s.andE₂.andE₁ ?_ ?_ _
  · ipra_rw [row_at] using [subst_integralRect]
    exact coeff_int (divided_valid _ s) (Common.pred_lt (Common.pos_of_one_le (size s)))
  · ipra_rw [row_at] using [subst_matEq]
    exact deflate_terminal _ _ _ (size s)

private theorem neighbors (i r : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (hk : Γ ⊢[PRAAx] lt (succ k) N) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx] NewtonDeflation.neighbors (weights row) (weights row)
      (base p U m H h X r) (base p U m H h Y (succ r)) k := by
  have a := compare_synthetic s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₁ (higher_term i s hk)
  have b := denom_pos h s.andE₁.andE₁
  let Y := divided p U m H h N X i
  have x := weight_at p U m H h X r (succ k) (add_succ (Γ := Γ) r k)
  have y := weight_at p U m H h Y (succ r) k (succ_add (Γ := Γ) r k)
  have z := weight_at p U m H h Y (succ r) (succ k)
    ((add_succ (Γ := Γ) (succ r) k).eqTrans (congrSucc (succ_add r k)))
  exact .andI (valLE_congr (valMin_congr y z) x (add_weight _ b a.andE₁))
    (valLE_congr (valMin_congr x z) y (add_weight _ b a.andE₂))

theorem step (i r : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx] NewtonDeflation.step (weights row) (weights row) N
      (base p U m H h X r) (base p U m H h Y (succ r)) (score p U m H h N X r i) := by
  refine .andI (remainder i r s) (.andI (terminal i r s) ?_)
  ipra_enter [hk] with [s] using [NewtonDeflation.subst_neighbors,subst_base,subst_divided,subst_valid]
  exact neighbors _ _ s hk

theorem decrease (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (high : Γ ⊢[PRAAx] valLT (minimum p U m H h N X r) (score p U m H h N X r i)) :
    let Y := divided p U m H h N X i
    Γ ⊢[PRAAx] valLE (minimum p U m H h N Y (succ r)) (minimum p U m H h N X r) ⋏
      lt (index p U m H h N Y (succ r)) (index p U m H h N X r) :=
  NewtonDeflation.decrease (size s) (step i r s) high

#print axioms initial_bounds
#print axioms step
#print axioms decrease

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
