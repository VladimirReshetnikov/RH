import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Step
import IPRADerivations.Analysis.Polynomials.Valuations.ClippedValue
import IPRADerivations.Analysis.Polynomials.Valuations.SymmetricLoss

/-!
# Choosing the largest evaluation as the division point

At each other grid point, the old evaluation is at most the new
one plus the valuation of the gap to the pivot. We keep the slope
offset in the bound, so the same statement applies after any
number of divisions.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open CyclotomicMatrix (compare_consecutive weighted subst_weighted)
open PrimePowerGauss (denom denom_pos loss)
open RationalCyclotomicLattice (localValue subst_localValue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h N X r i k u v d L : PTm n}

def raw (p U m H h N X i : PTm n) := localValue p U m H (value p U m H h N X i)
ipra_subst raw [subst_localValue,subst_value]

def args (p U m H h N X : PTm n) := pairT (pairT (pairT p U) (pairT m H)) (pairT (pairT h N) X)
ipra_subst args

def body : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := sndT (var (n := 2) 1)
  raw (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (sndT b) (var 0)

theorem body_at (p U m H h N X i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (args p U m H h N X) ≐ raw p U m H h N X i := by
  ipra_eval [body,args,subst_raw]

def pivot (p U m H h N X : PTm n) := valArgmax body (pw p h) (args p U m H h N X)
ipra_subst pivot [subst_valArgmax,subst_args]

def next (p U m H h N X : PTm n) := divided p U m H h N X (pivot p U m H h N X)
ipra_subst next [subst_divided,subst_pivot]

theorem pivot_lt (s : Γ ⊢[PRAAx] valid p U m H h N X) :
    Γ ⊢[PRAAx] lt (pivot p U m H h N X) (pw p h) :=
  valArgmax_lt _ _ (Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le s.andE₁.andE₁) h))

theorem pivot_ge (U m H N X : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw p h)) :
    Γ ⊢[PRAAx] valLE (raw p U m H h N X i) (raw p U m H h N X (pivot p U m H h N X)) :=
  valLE_congr (valEq_of_eq (body_at _ _ _ _ _ _ _ _))
    (valEq_of_eq (body_at _ _ _ _ _ _ _ _)) (valArgmax_ge _ _ hi)

theorem score_le_pivot (U m H N X r : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw p h)) :
    Γ ⊢[PRAAx] valLE (score p U m H h N X r i)
      (score p U m H h N X r (pivot p U m H h N X)) :=
  valAdd_mono (pivot_ge _ _ _ _ _ hi) (valLE_refl _)

private theorem move_weight (r : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (a : Γ ⊢[PRAAx] valLE u (valAdd v L)) :
    Γ ⊢[PRAAx] valLE (weighted u r d) (valAdd (weighted v (succ r) d) L) :=
  valLE_trans (valAdd_mono a (valLE_refl _))
    (valLE_trans (SymmetricLoss.swap _ _ _).andE₁
      (valAdd_mono (valAdd_mono (valLE_refl _) (valLE_valFin _ _ _ _ hd hd
        (by ipra_le sl (zero_le d)))) (valLE_refl _)))

theorem after_pivot (r : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (hi : Γ ⊢[PRAAx] lt (pivot p U m H h N X + succ k) (pw p h)) :
    let b := pivot p U m H h N X + succ k
    Γ ⊢[PRAAx] valLE (score p U m H h N X r b)
      (valAdd (score p U m H h N (next p U m H h N X) (succ r) b) (loss p (denom p h) k)) := by
  have small : Γ ⊢[PRAAx] lt (succ k) (pw p h) := by
    ipra_le sl hi + sl (zero_le (pivot p U m H h N X))
  have e := compare_consecutive s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₁ small
    (evaluation_right (pivot p U m H h N X) (succ k) s)
  exact move_weight _ (denom_pos _ s.andE₁.andE₁)
    (valLE_trans (valLE_min (pivot_ge _ _ _ _ _ hi) (valLE_refl _)) e)

theorem before_pivot (r : PTm n) (s : Γ ⊢[PRAAx] valid p U m H h N X)
    (hi : Γ ⊢[PRAAx] lt i (pivot p U m H h N X)) :
    Γ ⊢[PRAAx] valLE (score p U m H h N X r i)
      (valAdd (score p U m H h N (next p U m H h N X) (succ r) i)
        (loss p (denom p h) (monus (pivot p U m H h N X) (succ i)))) := by
  let k := monus (pivot p U m H h N X) (succ i)
  have a : Γ ⊢[PRAAx] i + succ k ≐ pivot p U m H h N X :=
    (add_succ _ _).eqTrans ((succ_add _ _).eqSymm.eqTrans (eq_add_of_le hi).eqSymm)
  have small : Γ ⊢[PRAAx] lt (succ k) (pw p h) := by
    ipra_le sl (pivot_lt s) + sl (zero_le i) with natEq a
  have e := compare_consecutive s.andE₁ s.andE₂.andE₁ s.andE₂.andE₂.andE₁ small
    (evaluation_left i (succ k) s)
  ipra_rw [a] at e using [subst_valLE,subst_valMin,subst_localValue,subst_value,subst_valAdd,subst_divided]
  exact move_weight _ (denom_pos _ s.andE₁.andE₁) (valLE_trans
    (valLE_min (valLE_refl _) (pivot_ge _ _ _ _ _ (lt_of_le_of_lt (le_of_lt hi) (pivot_lt s)))) e)

#print axioms pivot_lt
#print axioms score_le_pivot
#print axioms before_pivot
#print axioms after_pivot

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage
