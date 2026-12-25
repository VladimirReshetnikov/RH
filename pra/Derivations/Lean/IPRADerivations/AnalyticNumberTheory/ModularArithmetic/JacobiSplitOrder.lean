import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalReading
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiKrylovReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveSeedPeriod

/-! # Exact order from a normalized row of a split matrix

The unit label one reads a primitive root of order M. Consequently a
return of the normalized vector already forces divisibility by M. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power subst_power period_multiple)
open RationalLevelPrefix (nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (eqAt symmAt transAt natural_reading)
open RationalMetricGraph (scalar_identity_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m H : PTm n}

theorem split_order_dvd {j : PTm n} (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (hit : Γ ⊢[PRAAx] matEq (matMul (power T m j) X m m one) X m one) :
    Γ ⊢[PRAAx] dvd M j := by
  have unit := Gcd.coprime_symm (coprime_one (Γ := Γ) M)
  have read := read_power j hq ht hx rows norm (u := one) hm unit
  have eq := matMul_congr_right (nextRow H one m) one m one hit
  have scalar := transAt hq (symmAt hq read)
    (transAt hq (eqAt hq eq) (normalized_at norm (u := one) hm unit))
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  have same := natural_reading (b := one) hq scalar z z (scalar_identity_cell _ z z)
    (identityMat_diag _ _ _ z z (.eqRefl _))
  ipra_rw [Common.pw_one q] at same using [rem,subst_ap2]
  exact primitive_period_dvd (primitive_step_order hq hh level unit)
    (same.eqTrans (Euler.rem_small hq.andE₁ hq.andE₁))

theorem split_order (j : PTm n) (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m) :
    Γ ⊢[PRAAx] Fm.iff (matEq (power T m j) (identityMat m) m m) (dvd M j) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact split_order_dvd hq.wk hh.wk level.wk hm.wk ht.wk hx.wk rows.wk norm.wk
      (matEq_trans (matMul_congr_left X m m one Prf.hyp0) (matMul_id_left X m one))
  · have d : dvd M j :: Γ ⊢[PRAAx] dvd M j := Prf.hyp0
    ipra_rw [(factor_of_dvd d).eqTrans (mul_comm _ _)] using [subst_matEq,subst_power]
    exact period_multiple (quo j M) period.wk

theorem split_order_all (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (hm : Γ ⊢[PRAAx] le two M)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m) :
    Γ ⊢[PRAAx] Fm.all (Fm.iff
      (matEq (power (Syn.shift T) (Syn.shift m) (var 0))
        (identityMat (Syn.shift m)) (Syn.shift m) (Syn.shift m)) (dvd (Syn.shift M) (var 0))) := by
  ipra_enter [] with [hq,hh,level,hm,ht,hx,rows,norm,period] using [Fermat.subst_prime,
    subst_integralRect,subst_splitRows,subst_normalized,subst_matEq,subst_power,subst_identityMat]
  exact split_order _ hq hh level hm ht hx rows norm period

#print axioms split_order_all
#print axioms split_order_dvd
#print axioms split_order

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
