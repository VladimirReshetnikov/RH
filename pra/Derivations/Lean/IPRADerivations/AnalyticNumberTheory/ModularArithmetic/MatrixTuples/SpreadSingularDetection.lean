import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSearch

/-! Read a place, pivot and vector from the selected tuple word.
Each row and its kernel vector use the same matrix label. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open SpreadDualVolume (dimension matrices support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def badPivot (p N s w : PTm n) := pivot p N (badVector p N w (badPlace p N s w))

def location (M : PTm 2) : PTm 2 :=
  let z := var 1
  badPlace (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (inst2 M (var 0) z)

def position (M : PTm 2) : PTm 2 :=
  let z := var 1
  badPivot (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z)) (inst2 M (var 0) z)

def component (M : PTm 2) (p N x z l j : PTm n) :=
  digit p (badVector p N (inst2 M x z) l) j

def vector (M : PTm 2) : PTm 2 :=
  let a := sndT (var 1)
  let z := sndT a
  component M (fstT (fstT z)) (sndT (fstT z)) (fstT a) z (fstT (var 1)) (var 0)

ipra_subst badPivot
ipra_subst component

theorem location_at (M : PTm 2) (p N s t x : PTm n) :
    let z := args p N s t
    Γ ⊢[PRAAx] inst2 (location M) x z ≐ badPlace p N s (inst2 M x z) := by
  unfold args
  ipra_eval [location,subst_badPlace]

theorem position_at_word (M : PTm 2) (p N s t x : PTm n) :
    let z := args p N s t
    Γ ⊢[PRAAx] inst2 (position M) x z ≐ badPivot p N s (inst2 M x z) := by
  unfold args
  ipra_eval [position,subst_badPivot]

theorem vector_at (M : PTm 2) (p N s t x l j : PTm n) :
    let z := args p N s t
    Γ ⊢[PRAAx] inst2 (vector M) j (pairT l (pairT x z)) ≐ component M p N x z l j := by
  unfold args
  ipra_eval [vector,subst_component]

theorem residue_at (M : PTm 2) (p N s t x l j : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let z := args p N s t
    Γ ⊢[PRAAx] rem (inst2 (vector M) j (pairT l (pairT x z))) p ≐
      digit p (badVector p N (inst2 M x z) l) j := by
  intro z
  have pos := Common.pos_of_two_le hp
  refine (congrAp2 remF (vector_at _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (Division.div_mod_of_lt pos (div_mod_at pos).andE₂).andE₂

/-! Identify the row tested by the search with the dot
product used to recover a deleted column. This is an
equality of the full sums before reducing modulo p. -/

theorem row_value (M : PTm 2) (p N s t x l i : PTm n) :
    let z := args p N s t
    let w := inst2 M x z
    let y := pairT l (pairT x z)
    Γ ⊢[PRAAx] dot (rowB (table M)) (vector M) N (pairT i y) y ≐
      rowValue p N w l (badVector p N w l) i := by
  dsimp only [dot,rowValue]
  refine sum_congr_bounded _ _ _ _ N ?_
  ipra_enter [hj] using [subst_args,subst_rowData,subst_badVector]
  refine (summand _ _ _ _ _).eqTrans ?_
  exact (congrMul (table_at M _ _ _ _ _ _ _ _) (vector_at M _ _ _ _ _ _ _)).eqTrans
    (factor_at _ _ _ _ _ _ _).eqSymm

theorem checked_vector (M : PTm 2) (p N s t x l : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : let w := inst2 M x (args p N s t)
         Γ ⊢[PRAAx] neg (inst2 candidate (badVector p N w l) (args p N w l) ≐ zero)) :
    let z := args p N s t
    let w := inst2 M x z
    Γ ⊢[PRAAx] witness (table M) (vector M) p N (pairT l (pairT x z))
      (pivot p N (badVector p N w l)) := by
  dsimp only
  let w := inst2 M x (args p N s t)
  have a := candidate_read p N w l (badVector p N w l) h
  have hv := a.andE₂.andE₂
  refine .andI (.andI a.andE₁ (.andI ?_ ?_)) ?_
  · exact (residue_at M _ _ _ _ _ _ _ hp).eqTrans a.andE₂.andE₁
  · ipra_enter [hj] with [hp] using [subst_pivot,subst_badVector,subst_args]
    exact (residue_at M _ _ _ _ _ _ _ hp).eqTrans (digit_before _ _ _ _ hj)
  · unfold w at hv
    unfold kernel
    ipra_enter [hi] with [hv] using [subst_dot,subst_vanishes,subst_badVector,subst_args]
    exact (congrAp2 remF (row_value M _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (read_row _ _ _ _ _ _ hv hi)

/-! Count the words that pass the normalized kernel search.
There is no witness premise in the volume bound. Identifying
this list with invertible tuples requires the converse at a
prime. -/

def survivors (p N s : PTm n) := amount (opposite rejects) p N s zero

ipra_subst survivors

theorem flagged (p N s t i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (amount rejects p N s t)) :
    let M := selected rejects
    Γ ⊢[PRAAx] markedAt rejects (vector M) (location M) (position M) p N s t i := by
  intro M
  have h := (selection rejects _ _ _ _ _ hi).andE₂.andE₁
  have a := locate p N s t _ h
  dsimp only [markedAt]
  ipra_rw [location_at,position_at_word] using [subst_witness]
  exact .andI a.andE₁ (checked_vector M _ _ _ _ _ _ hp a.andE₂.andE₂)

theorem sound (p N s t : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let M := selected rejects
    Γ ⊢[PRAAx] flags rejects (vector M) (location M) (position M) p N s t := by
  intro M
  unfold flags
  ipra_enter [hi] with [hp] using [subst_amount,subst_markedAt]
  exact flagged _ _ _ _ _ hp hi

theorem volume_bound (p r k s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    Γ ⊢[PRAAx] le (matrices p r k s) (survivors p (dimension r k) s * two) :=
  half _ _ _ _ _ _ _ _ _ hp hs (sound _ _ _ _ hp)

theorem level (U X R Y : PTm 3) (A b h d V S ρ v B : PTm 2) (p r k t s H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (l : Γ ⊢[PRAAx] perPlace U X R Y A b h d V S ρ v B p r k t s)
    (card : Γ ⊢[PRAAx] le H (ap2 (prodF B) s t)) :
    Γ ⊢[PRAAx] le (support p r k s*H) (survivors p (dimension r k) s * two) :=
  level_of_filter U X R Y A b h d V S ρ v B _ _ _ _ _ _ _ _ _ _ _ hp hs l card (sound _ _ _ _ hp)

#print axioms residue_at
#print axioms row_value
#print axioms checked_vector
#print axioms sound
#print axioms volume_bound
#print axioms level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
