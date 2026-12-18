import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Product

/-!
# Gauss targets for a distinguished polynomial and linear factors

The last row has constant term of valuation at most β. Every
preceding row has a unit linear coefficient. Their joint Gauss
budget at slope 1/L is β+F/L where F counts the preceding rows.
Higher coefficients have no effect on this upper bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicAverage (targets)
open CyclotomicMatrix (gauss subst_gauss coefficients_at)
open PrimePowerGauss (denom)
open RationalCyclicAction (commutes difference subst_difference)
open RationalCyclotomicLattice (action localValue subst_localValue valid_of_action)
open RationalLatticeDivisibility (gauge_mul gauge_congr gauge_identity)
open RationalMatrixAlgebra
open RationalMatrixHorner (input input_at integral subst_integral central subst_central)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H A N F β L i x X Y : PTm n}

theorem unit_value (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (c : Γ ⊢[PRAAx] commutes X (difference U m) m)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (inv : Γ ⊢[PRAAx] matEq (matMul Y X m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] valLE (localValue p U m H X) valZero := by
  have v := valid_of_action hp a
  have e := gauge_congr v (integralRect_matMul _ _ _ _ _ _ hp y x) (integralRect_identityMat _ _ hp) inv
  have h := gauge_identity v (le_congr (.eqRefl one) dim.eqSymm v.andE₂.andE₁)
  exact valLE_trans (valAdd_le_right _ _) (valLE_trans (gauge_mul v c y x)
    (valLE_trans e.andE₁ h.andE₁))

private theorem at_coefficient (p U m H x L : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] valLE (gauss input p U m H x N one L)
      (valAdd (localValue p U m H (entry x i)) (valFin i L)) := by
  refine valLE_trans (gaussVal_le_weight _ _ _ _ hi) ?_
  unfold gaussWeight
  ipra_rw [coefficients_at,input_at,Common.mul_one_right] using [subst_valLE,subst_valAdd,
    subst_localValue,subst_valFin]
  exact valLE_refl _

theorem constant_bound (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le one L)
    (b : Γ ⊢[PRAAx] valLE (localValue p U m H (entry x zero)) β) :
    Γ ⊢[PRAAx] valLE (gauss input p U m H x N one L) β :=
  valLE_trans (at_coefficient _ _ _ _ _ _ (i := zero) hN)
    (valLE_trans (valAdd_mono b (valLE_valFin zero L zero one hL (le_refl _) (by ipra_le sl (le_refl zero))))
      (valAdd_zero_right _).andE₁)

theorem linear_bound (L : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (b : Γ ⊢[PRAAx] valLE (localValue p U m H (entry x one)) valZero) :
    Γ ⊢[PRAAx] valLE (gauss input p U m H x N one L) (valFin one L) :=
  valLE_trans (at_coefficient _ _ _ _ _ _ (i := one) hN)
    (valLE_trans (valAdd_mono b (valLE_refl _)) (valAdd_zero_left _).andE₁)

def family (p U m H A N F β : PTm n) :=
  (Fm.all (lt (var 0) (succ (Syn.shift F)) ⟶
    integral input (Syn.shift p) (Syn.shift m) (Syn.shift N) (entry (Syn.shift A) (var 0)) ⋏
    central (Syn.shift m) (Syn.shift N) (entry (Syn.shift A) (var 0))
      (difference (Syn.shift U) (Syn.shift m)))) ⋏
  (Fm.all (lt (var 0) (Syn.shift F) ⟶ valLE (localValue (Syn.shift p) (Syn.shift U)
    (Syn.shift m) (Syn.shift H) (entry (entry (Syn.shift A) (var 0)) one)) valZero)) ⋏
  valLE (localValue p U m H (entry (entry A F) zero)) β
ipra_subst family [subst_integral,subst_central,subst_entry,subst_difference,subst_valLE,
  subst_localValue,subst_valZero,Syn.subst_shift,Syn.shift_subst]

def parameters (A F β L : PTm n) := pairT A (pairT F (pairT β L))
ipra_subst parameters

def polynomials : PTm 2 := entry (fstT (var 1)) (var 0)

def budgets : PTm 2 :=
  let b := sndT (var (n := 2) 1)
  valIte (monus (fstT b) (var 0)) (fstT (sndT b)) (valFin one (sndT (sndT b)))

theorem polynomials_at (A F β L i : PTm n) :
    Γ ⊢[PRAAx] inst2 polynomials i (parameters A F β L) ≐ entry A i := by
  ipra_eval [polynomials,parameters,subst_entry]

theorem budgets_at (A F β L i : PTm n) :
    Γ ⊢[PRAAx] inst2 budgets i (parameters A F β L) ≐ valIte (monus F i) β (valFin one L) := by
  ipra_eval [budgets,parameters,subst_valIte,subst_valFin]

theorem targets_family (hN : Γ ⊢[PRAAx] le two N) (hL : Γ ⊢[PRAAx] le one L)
    (v : Γ ⊢[PRAAx] family p U m H A N F β) :
    Γ ⊢[PRAAx] targets polynomials budgets p U m H N (parameters A F β L) (succ F) one L := by
  unfold targets
  ipra_enter [hi] with [hN,hL,v] using [subst_family,subst_integral,subst_inst2,subst_parameters,
    subst_valLE,subst_gauss]
  ipra_scope j sh _
  ipra_rw [polynomials_at,budgets_at] using [subst_integral,subst_valLE,subst_gauss]
  ipra_specialize v.andE₁ at j as e with [hi] using [subst_integral,subst_central,subst_entry,subst_difference]
  refine .andI e.andE₁ ?_
  ipra_cases lt_succ_cases hi as [b,q] with [v,hN,hL]
  · ipra_specialize v.andE₂.andE₁ at j as u with [b] using [subst_valLE,subst_localValue,
      subst_entry,subst_valZero]
    exact valLE_trans (linear_bound _ hN u)
      (valEq_of_eq (valIte_pos _ _ (Common.one_le_monus_of_lt _ _ b))).andE₂
  · ipra_rw [q] using [subst_valLE,subst_gauss,subst_entry,subst_valIte]
    exact valLE_trans (constant_bound (le_trans Common.one_le_two hN) hL v.andE₂.andE₂)
      (valEq_of_eq (valIte_zero _ _ (monus_self _))).andE₂

theorem central_family (L : PTm n) (v : Γ ⊢[PRAAx] family p U m H A N F β) :
    Γ ⊢[PRAAx] centralRows polynomials m N (parameters A F β L) (succ F) (difference U m) := by
  unfold centralRows
  ipra_enter [hi] with [v] using [subst_family,subst_central,subst_inst2,subst_parameters,subst_difference]
  ipra_scope j sh _
  ipra_specialize v.andE₁ at j as e with [hi] using [subst_integral,subst_central,subst_entry,subst_difference]
  ipra_rw [polynomials_at] using [subst_central]
  exact e.andE₂

theorem budget_sum (A F β : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] valEq (valSum budgets (succ F) (parameters A F β L)) (valAdd β (valFin F L)) := by
  ipra_rw [valSum_succ,budgets_at,valIte_zero _ _ (monus_self F)] using [subst_valEq,subst_valAdd]
  refine valEq_trans (valAdd_comm _ _) (valAdd_congr (valEq_refl _) ?_)
  refine valEq_trans (valSum_const _ _ _ (valFin one L) ?_)
    (valEq_trans (valNatMul_valFin _ _ hL) (valEq_of_eq ?_))
  · ipra_enter [hi] using [subst_valEq,subst_inst2,subst_parameters,subst_valFin]
    exact valEq_of_eq ((budgets_at _ _ _ _ _).eqTrans
      (valIte_pos _ _ (Common.one_le_monus_of_lt _ _ hi)))
  · ipra_rw [Common.mul_one_right] using [subst_valFin]

#print axioms unit_value
#print axioms constant_bound
#print axioms linear_bound
#print axioms targets_family
#print axioms central_family
#print axioms budget_sum

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
