import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiRow
import IPRADerivations.Combinatorics.NewtonBernoulliPrefix
import IPRADerivations.Foundations.NaturalParameterSum

/-! # Summing the residue-class power identity

The parameters N and m stay fixed while the length of the prefix
varies. No coprimality assumption is needed for this step. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (powerSum subst_powerSum powerSum_zero powerSum_succ)
open LeanProofs.IPRA.Foundations.NaturalParameterSum (sum subst_sum initial step)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c a : PTm n}

def shiftedBody : PTm 6 := shifted (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)
def shiftedSum (N m c e a j : PTm n) := sum shiftedBody N m c e a j
ipra_subst shiftedSum [subst_sum]

theorem shiftedSum_succ (N m c e a j : PTm n) :
    Γ ⊢[PRAAx] shiftedSum N m c e a (succ j) ≐ shiftedSum N m c e a j + shifted N m c e a j := by
  simpa only [shiftedSum,shiftedBody,subst_shifted,Syn.subst_var,Matrix.cons_val] using
    step (Γ := Γ) shiftedBody N m c e a j

def linearBody : PTm 6 := linear (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)
def linearSum (N m c e a j : PTm n) := sum linearBody N m c e a j
ipra_subst linearSum [subst_sum]

theorem linearSum_succ (N m c e a j : PTm n) :
    Γ ⊢[PRAAx] linearSum N m c e a (succ j) ≐ linearSum N m c e a j + linear N m c e a j := by
  simpa only [linearSum,linearBody,subst_linear,Syn.subst_var,Matrix.cons_val] using
    step (Γ := Γ) linearBody N m c e a j

def quadraticBody : PTm 6 := quadratic (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)
def quadraticSum (N m c e a j : PTm n) := sum quadraticBody N m c e a j
ipra_subst quadraticSum [subst_sum]

theorem quadraticSum_succ (N m c e a j : PTm n) :
    Γ ⊢[PRAAx] quadraticSum N m c e a (succ j) ≐ quadraticSum N m c e a j + quadratic N m c e a j := by
  simpa only [quadraticSum,quadraticBody,subst_quadratic,Syn.subst_var,Matrix.cons_val] using
    step (Γ := Γ) quadraticBody N m c e a j

private theorem advance (e j : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (ih : Γ ⊢[PRAAx] pw c (succ e) * powerSum N (succ e) a j + (m*m)*(N*N)*quadraticSum N m c e a j ≐
      shiftedSum N m c e a j + m*(succ e*N*pw c e)*linearSum N m c e a j) :
    Γ ⊢[PRAAx] pw c (succ e) * powerSum N (succ e) a (succ j) +
      (m*m)*(N*N)*quadraticSum N m c e a (succ j) ≐
      shiftedSum N m c e a (succ j) + m*(succ e*N*pw c e)*linearSum N m c e a (succ j) := by
  ipra_lc natEq ih + natEq (row e j ha hm hc) +
    𝔞 (pw c (succ e)) * natEq (powerSum_succ (Γ := Γ) N (succ e) a j) +
    𝔞 (m*m*(N*N)) * natEq (quadraticSum_succ (Γ := Γ) N m c e a j) -
    natEq (shiftedSum_succ (Γ := Γ) N m c e a j) -
    𝔞 (m*(succ e*N*pw c e)) * natEq (linearSum_succ (Γ := Γ) N m c e a j)

theorem sum_rows (e j : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) :
    Γ ⊢[PRAAx] pw c (succ e) * powerSum N (succ e) a j + (m*m)*(N*N)*quadraticSum N m c e a j ≐
      shiftedSum N m c e a j + m*(succ e*N*pw c e)*linearSum N m c e a j := by
  ipra_induct j using [subst_powerSum,subst_quadraticSum,subst_linearSum,subst_shiftedSum]
  · ipra_lc [quadraticSum,shiftedSum,linearSum]
      𝔞 (pw c (succ e)) * natEq (powerSum_zero (Γ := Γ) N (succ e) a) +
      𝔞 (m*m*(N*N)) * natEq (initial (Γ := Γ) quadraticBody N m c e a) -
      natEq (initial (Γ := Γ) shiftedBody N m c e a) -
      𝔞 (m*(succ e*N*pw c e)) * natEq (initial (Γ := Γ) linearBody N m c e a)
  · ipra_step [ih] with [ha,hm,hc] using [subst_powerSum,subst_quadraticSum,subst_linearSum,
      subst_shiftedSum,pw,rem,subst_ap2]
    exact advance _ _ ha hm hc ih

#print axioms shiftedSum_succ
#print axioms linearSum_succ
#print axioms quadraticSum_succ
#print axioms sum_rows

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
