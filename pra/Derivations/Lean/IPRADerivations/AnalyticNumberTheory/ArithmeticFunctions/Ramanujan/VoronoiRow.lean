import IPRADerivations.Algebra.PowerBackwardDifference
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueCarry

/-! # One summand of the Voronoi congruence

For a fixed lower digit a, multiply a+iN by c and reduce modulo
Nm. The first-order term is the quotient times (a+iN)^e. Keep the
higher-order term as an explicit natural multiple of (Nm)². -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Algebra.PowerBackwardDifference (tail subst_tail expansion)
open LiftedResidue (position subst_position carry subst_carry carry_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c a : PTm n}

def shifted (N m c e a i : PTm n) := pw (a + position N m c a i * N) (succ e)
ipra_subst shifted [pw,subst_ap2,subst_position]

def linear (N m c e a i : PTm n) := carry N m c a i * pw (a+i*N) e
ipra_subst linear [subst_carry,pw,subst_ap2]

def quadratic (N m c e a i : PTm n) :=
  let q := carry N m c a i
  q*q * tail ((a+i*N)*c) (a + position N m c a i * N) e
ipra_subst quadratic [subst_carry,subst_tail,subst_position]

theorem row (e i : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) :
    Γ ⊢[PRAAx] pw c (succ e) * pw (a+i*N) (succ e) + (m*m)*(N*N)*quadratic N m c e a i ≐
      shifted N m c e a i + m*(succ e*N*pw c e)*linear N m c e a i := by
  ipra_lc [quadratic,shifted,linear] natEq (expansion e (carry_eq i ha hm hc)) -
    natEq (pw_mul_bases (Γ := Γ) (a+i*N) c (succ e)) +
    𝔞 (succ e*m*N*carry N m c a i) * natEq (pw_mul_bases (Γ := Γ) (a+i*N) c e)

#print axioms subst_shifted
#print axioms subst_linear
#print axioms subst_quadratic
#print axioms row

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
