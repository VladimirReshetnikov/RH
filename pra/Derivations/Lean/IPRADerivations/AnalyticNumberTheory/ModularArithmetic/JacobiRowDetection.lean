import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowInverse

/-! # Detecting matrix congruence on the unit rows of a split table

Nonunit rows vanish modulo the prime. The integral left inverse
therefore recovers the full congruence from the unit rows alone. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_matMul_right peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub matMul_sub_right)
open RationalMatrixValuation (modAt subst_modAt eqAt bound_of_divisible divide_integral
  rowsDivisible separate_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m H A B r u : PTm n}

def unitAgreement (q M H A B m r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    modAt (Syn.shift q) one
      (matMul (nextRow (Syn.shift H) (var 0) (Syn.shift m)) (Syn.shift A) one (Syn.shift m) (Syn.shift r))
      (matMul (nextRow (Syn.shift H) (var 0) (Syn.shift m)) (Syn.shift B) one (Syn.shift m) (Syn.shift r))
      one (Syn.shift r))

ipra_subst unitAgreement {k} [↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_nextRow,
  Syn.subst_shift,Syn.shift_subst]

theorem unitAgreement_at (agree : Γ ⊢[PRAAx] unitAgreement q M H A B m r)
    (hu : Γ ⊢[PRAAx] lt u M) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] modAt q one (matMul (nextRow H u m) A one m r)
      (matMul (nextRow H u m) B one m r) one r := by
  ipra_elim agree at u with [hu,unit] using
    [unitAgreement,↓Gcd.subst_gcd,subst_modAt,subst_matMul,subst_nextRow]

private theorem difference_row {L : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (row : Γ ⊢[PRAAx] splitRow q h M T m L u)
    (ha : Γ ⊢[PRAAx] integralRect q A m r) (hb : Γ ⊢[PRAAx] integralRect q B m r)
    (agree : Γ ⊢[PRAAx] (gcd u M ≐ one) ⟶ modAt q one (matMul L A one m r)
      (matMul L B one m r) one r) :
    Γ ⊢[PRAAx] peDivRect q one (matMul L (matSub A B m r) one m r) one r := by
  ipra_cases eq_or_ne (gcd u M) one as [unit,off] with [hq,row,ha,hb,agree]
  · exact peDivRect_congr_matEq hq (matMul_sub_right L A B one m r)
      (divide_integral hq (agree.impE unit))
  · exact peDivRect_matMul_right hq (row.andE₂.impE off) (integralRect_matSub hq ha hb)

theorem detect_rows (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (ha : Γ ⊢[PRAAx] integralRect q A m r) (hb : Γ ⊢[PRAAx] integralRect q B m r)
    (agree : Γ ⊢[PRAAx] unitAgreement q M H A B m r) :
    Γ ⊢[PRAAx] modAt q one A B m r := by
  have inv := row_inverse hq hh level size ht hx rows norm
  refine bound_of_divisible (e := one) (A := matSub A B m r) hq
    (separate_rows hq inv.andE₁ (eqAt hq inv.andE₂) ?_)
  unfold rowsDivisible
  ipra_enter [hu] with [hq,ha,hb] using [Fermat.subst_prime,subst_integralRect,
    subst_peDivRect,subst_matMul,subst_nextRow,subst_matSub]
  exact difference_row hq (rows.allOpen.wk.impE hu) ha hb (agree.allOpen.wk.impE hu)

#print axioms subst_unitAgreement
#print axioms unitAgreement_at
#print axioms detect_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
