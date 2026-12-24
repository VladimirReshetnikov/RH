import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTraceColumns
import IPRADerivations.Combinatorics.NewtonBernoulliDistribution

/-! # Ramanujan traces of the integer Newton coefficients

At degree e+1, distribution at the divisor d contributes d^e
and the Jordan summand supplies (N/d)^e. Their product N^e is
independent of d, so the same identity holds after summation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns

open_ipra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (beta subst_beta lifts subst_lifts distribution)
open JordanTotient (quotientRows jordan jordan_quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N d F : PTm n}

private theorem zero_balance (e : ℕ)
    (hW : Γ ⊢[PRAAx] ZT.eq (columnWeight N d) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (pw N (num e)) * (rectangle (betaBody (e+1))).cols.val d (pairT N N))
      (beta N (num (e+1)) zero * (quotientRows (e+1)).val d N) := by
  ipra_zlc 𝔞 (pw N (num e)) * column_zero (betaBody (e+1)) hW -
    ZT.toZ Γ (beta N (num (e+1)) zero) * jordan_term (Γ := Γ) e N d -
    (ZT.toZ Γ (beta N (num (e+1)) zero) * 𝔞 (pw (quo N d) (num e))) * hW

private theorem distribution_zero (e : ℕ) (hd : Γ ⊢[PRAAx] le one d)
    (eq : Γ ⊢[PRAAx] N ≐ d*F) :
    Γ ⊢[PRAAx] ZT.eq (beta N (num (e+1)) zero)
      (ZT.ofNat (pw d (num e)) * lifts N (num (e+1)) zero F d) := by
  have h := distribution F (num e) zero hd
  ipra_rw [eq.eqSymm,mul_zero d] at h using
    [subst_beta,subst_lifts,ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat]
  exact h

private theorem divisor_balance (e : ℕ) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one (quo N d)) (eq : Γ ⊢[PRAAx] N ≐ d * quo N d) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (pw N (num e)) * (rectangle (betaBody (e+1))).cols.val d (pairT N N))
      (beta N (num (e+1)) zero * (quotientRows (e+1)).val d N) := by
  have power : Γ ⊢[PRAAx] pw N (num e) ≐ pw d (num e) * pw (quo N d) (num e) :=
    (congrAp2 powF (.eqRefl (num e)) eq).eqTrans (pw_mul_bases _ _ _)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_eq (column_lifts (e+1) hF eq),
    ZT.toZ_eq (distribution_zero e hd eq),ZT.toZ_eq (jordan_term (Γ := Γ) e N d),
    ZT.toZ_ofNat,natEq power,Q.mk_mul,map_mul]
  ring

/-- This includes the zero index and all nondivisors, whose weights vanish. -/
theorem column_balance (e : ℕ) (N d : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (pw N (num e)) * (rectangle (betaBody (e+1))).cols.val d (pairT N N))
      (beta N (num (e+1)) zero * (quotientRows (e+1)).val d N) := by
  ipra_rcases zero_or_succ d as hz | hd with [hN]
  · exact zero_balance e (weight_zero_index N hz)
  ipra_rcases eq_or_ne (rem N d) zero as yes | no with [hN,hd]
  · have pos := Common.one_le_of_pos hd
    have fit := fitting_divisor N d hN pos yes
    exact divisor_balance e pos fit.andE₁ fit.andE₂.andE₂
  · exact zero_balance e (weight_nondivisor no)

/-- Sum of β_N(a) C_N(a) over 0 ≤ a < N at degree e+1. -/
def traceSum (e : ℕ) (N : PTm n) :=
  (rectangle (betaBody (e+1))).rows.sum N (pairT (succ N) N)
ipra_subst traceSum [ZB.subst_sum]

theorem trace_scaled (e : ℕ) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pw N (num e)) * traceSum e N)
      (beta N (num (e+1)) zero * ZT.ofNat (jordan (e+1) N)) := by
  have h := ZB.scaled_sum_eq (Γ := Γ) (rectangle (betaBody (e+1))).cols (quotientRows (e+1))
    (ZT.ofNat (pw N (num e))) (beta N (num (e+1)) zero) (succ N) (pairT N N) N (by
      ipra_enter [_hd] with [hN] using [ZB.subst_val,subst_beta,ZT.subst_ofNat,pw,subst_ap2,PTm.subst_num]
      exact column_balance e _ _ hN)
  apply ZT.derive
  have result := ZT.toZ_eq h
  simp only [traceSum,ZT.toZ_mul,ZB3.toZ_fubini,ZT.toZ_eq (jordan_quotient (e+1) hN)] at result ⊢
  exact result

/-- A signed value c N^(e+1) at zero gives the trace c N J_{e+1}(N). -/
theorem trace_of_value (e : ℕ) {c : ZT n} (hN : Γ ⊢[PRAAx] le one N)
    (hv : Γ ⊢[PRAAx] ZT.eq (beta N (num (e+1)) zero) (c * ZT.ofNat (pw N (num (e+1))))) :
    Γ ⊢[PRAAx] ZT.eq (traceSum e N) (ZT.ofNat N * (c * ZT.ofNat (jordan (e+1) N))) := by
  have step : Γ ⊢[PRAAx] pw N (num (e+1)) ≐ pw N (num e) * N := pw_succ N (num e)
  apply zt_mul_eq_cancel_nat_left (pw_one_le hN (num e))
  ipra_lc ZT.toZ_eq (trace_scaled e hN) + 𝔞 (jordan (e+1) N) * ZT.toZ_eq hv +
    (ZT.toZ Γ c * 𝔞 (jordan (e+1) N)) * natEq step

#print axioms column_balance
#print axioms subst_traceSum
#print axioms trace_scaled
#print axioms trace_of_value

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceColumns
