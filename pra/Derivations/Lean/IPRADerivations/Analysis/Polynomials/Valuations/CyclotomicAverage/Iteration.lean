import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Total

/-!
# Iterating adaptive divisions

If the initial total were larger than M·G plus J times the grid
charge, each of the first J+1 pivots would have score above G.
As long as J bounds the initial last Gauss index, this is impossible.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open CyclotomicMatrix (gauss last)
open PrimePowerGauss (denom)
open RationalMatrixHorner (input integral subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h N X Y r G J k : PTm n}

private def update : PTm 3 :=
  let a := fstT (var (n := 3) 2)
  let b := fstT (sndT (var (n := 3) 2))
  next (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT b) (sndT b) (var 1)

def state (p U m H h N X r : PTm n) :=
  ap2 (rec2 (sndT (sndT (var 0))) update) r (args p U m H h N X)
ipra_subst state [subst_args]

theorem state_zero (p U m H h N X : PTm n) :
    Γ ⊢[PRAAx] state p U m H h N X zero ≐ X := by
  ipra_eval [state,args]

theorem state_succ (p U m H h N X r : PTm n) :
    Γ ⊢[PRAAx] state p U m H h N X (succ r) ≐ next p U m H h N (state p U m H h N X r) := by
  ipra_eval [state,args,update,subst_next]

private def budget (p h G J : PTm n) :=
  valAdd (valNatMul (pw p h) G) (valNatMul J (charge p h))
ipra_subst budget [subst_valAdd,subst_valNatMul,subst_charge]

private def invariant (p U m H h N X G J r Y : PTm n) :=
  integral input p m N Y ⋏ valLE (minimum p U m H h N Y r) G ⋏
  le (r + index p U m H h N Y r) J ⋏
  valLE (total p U m H h N X zero G)
    (valAdd (total p U m H h N Y r G) (valNatMul r (charge p h)))
ipra_subst invariant [subst_integral,subst_valLE,subst_minimum,subst_index,subst_total,
  subst_valAdd,subst_valNatMul,subst_charge]

private theorem pivot_high (bad : Γ ⊢[PRAAx] valLT (budget p h G J) (total p U m H h N X zero G))
    (s : Γ ⊢[PRAAx] invariant p U m H h N X G J r Y) :
    Γ ⊢[PRAAx] valLT G (score p U m H h N Y r (pivot p U m H h N Y)) := by
  ipra_cases valLE_or_valLT (score p U m H h N Y r (pivot p U m H h N Y)) G as [lo,hi] with [bad,s]
  · have le := le_trans (le_add_right _ _) s.andE₂.andE₂.andE₁
    have a := valLE_trans s.andE₂.andE₂.andE₂
      (valAdd_mono (total_low lo).andE₁ (valNatMul_le_of_le_nat _ le))
    exact (valLE_and_valLT_absurd a bad).botE _
  · exact hi

private theorem advance (v : Γ ⊢[PRAAx] valid p U m H h N X)
    (bad : Γ ⊢[PRAAx] valLT (budget p h G J) (total p U m H h N X zero G))
    (s : Γ ⊢[PRAAx] invariant p U m H h N X G J r Y) :
    Γ ⊢[PRAAx] invariant p U m H h N X G J (succ r) (next p U m H h N Y) := by
  have z : Γ ⊢[PRAAx] valid p U m H h N Y :=
    .andI v.andE₁ (.andI v.andE₂.andE₁ (.andI v.andE₂.andE₂.andE₁ (.andI (size v) s.andE₁)))
  have d := decrease z (valLT_of_le_of_lt s.andE₂.andE₁ (pivot_high bad s))
  refine .andI (divided_valid _ z).andE₂.andE₂.andE₂.andE₂
    (.andI (valLE_trans d.andE₁ s.andE₂.andE₁) (.andI ?_ ?_))
  · unfold next
    ipra_le sl s.andE₂.andE₂.andE₁ + sl d.andE₂
  · refine valLE_trans s.andE₂.andE₂.andE₂
      (valLE_trans (valAdd_mono (total_step _ _ z) (valLE_refl _)) ?_)
    exact valLE_trans (SymmetricLoss.swap _ _ _).andE₁ (valLE_trans (valAdd_assoc _ _ _).andE₁
      (valAdd_mono (valLE_refl _) (valNatMul_succ _ _).andE₂))

private theorem iterate (k : PTm n)
    (bad : Γ ⊢[PRAAx] valLT (budget p h G J) (total p U m H h N X zero G))
    (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (lo : Γ ⊢[PRAAx] valLE (minimum p U m H h N X zero) G)
    (idx : Γ ⊢[PRAAx] le (index p U m H h N X zero) J) :
    Γ ⊢[PRAAx] invariant p U m H h N X G J k (state p U m H h N X k) := by
  ipra_binduct k using [subst_invariant,subst_state]
  · ipra_rw [state_zero] using [subst_invariant]
    exact .andI s.andE₂.andE₂.andE₂.andE₂ (.andI lo (.andI (le_congr (zero_add _).eqSymm (.eqRefl _) idx)
      (valAdd_le_left _ _)))
  · ipra_step [ih] with [bad,s] using [subst_valid,subst_invariant,subst_state,subst_valLT,subst_budget,subst_total]
    ipra_rw [state_succ] using [subst_invariant]
    exact advance s bad ih

theorem total_bound (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (lo : Γ ⊢[PRAAx] valLE (gauss input p U m H X N one (denom p h)) G) :
    Γ ⊢[PRAAx] valLE (total p U m H h N X zero G)
      (valAdd (valNatMul (pw p h) G) (valNatMul (last input p U m H X N h) (charge p h))) := by
  let j := last input p U m H X N h
  ipra_cases valLE_or_valLT (total p U m H h N X zero G) (budget p h G j) as [ok,bad] with [s,lo]
  · exact ok
  · have a := initial_bounds p U m H h X (size s)
    have b := iterate (succ j) bad s (valLE_trans a.andE₁ lo) a.andE₂
    exact not_succ_le_self j _ (le_trans (le_add_right _ _) b.andE₂.andE₂.andE₁)

#print axioms total_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
