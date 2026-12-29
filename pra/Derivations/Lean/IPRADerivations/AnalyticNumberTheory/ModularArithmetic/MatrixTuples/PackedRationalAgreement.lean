import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalEntries

/-! # Matrix congruence detected by packed residues

For two matrices integral at p, a valuation bound k on every entry
of their difference is equivalent to equality of their packed codes
modulo p^k. This also covers k = 0 and empty rectangles. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open RationalPrimeSumFloor (atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k x : PTm n}

theorem atLeast_of_sDivisible (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] sDivisible p k x) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) x := by
  have den := denominator_valuation_zero p x hp h.andE₁
  unfold atLeast
  ipra_enter [nz] with [hp,h,den]
  have bound := Valuation.exponent_le_of_dvd hp.andE₁ (Common.pos_of_one_le nz) h.andE₂
  exact le_congr ((congrAdd (.eqRefl _) den).eqTrans (add_zero _)).eqSymm
    (add_zero _).eqSymm bound

#print axioms atLeast_of_sDivisible

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integral_add integral_negative)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (integralRect subst_integralRect integralRect_at)
open RationalMatrixTraceAndProjectors (matSub_at subst_matSub)
open RationalMatrixValuation (modAt subst_modAt bound boundRow cell_bound)
open RationalPrimeDivisibility (sDivisible_of_atLeast atLeast_of_sDivisible
  scalar_residue_eq_of_agreement agreement_of_scalar_residue_eq)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B m d : PTm n}

theorem localPack_eq_of_modAt (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) (hb : Γ ⊢[PRAAx] integralRect p B m d)
    (e : Γ ⊢[PRAAx] modAt p k A B m d) :
    Γ ⊢[PRAAx] localPack p k m d A ≐ localPack p k m d B := by
  refine ext (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    (localPack_lt _ _ _ _ hp) (localPack_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,ha,hb,e] using [Fermat.subst_prime,subst_integralRect,subst_modAt,
    subst_entry,subst_localPack,subst_ap2]
  have a := integralRect_at ha hi hj
  have b := integralRect_at hb hi hj
  refine (localPack_at _ _ hp hi hj).eqTrans ((scalar_residue_eq_of_agreement hp a b ?_).eqTrans
    (localPack_at _ _ hp hi hj).eqSymm)
  exact sDivisible_of_atLeast (integral_add _ _ _ hp a (integral_negative _ _ hp b))
    (floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj).eqSymm)
      (cell_bound e hi hj))

theorem modAt_of_localPack_eq (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) (hb : Γ ⊢[PRAAx] integralRect p B m d)
    (e : Γ ⊢[PRAAx] localPack p k m d A ≐ localPack p k m d B) :
    Γ ⊢[PRAAx] modAt p k A B m d := by
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,ha,hb,e] using [Fermat.subst_prime,subst_integralRect,subst_localPack,
    subst_atLeast,subst_cell,subst_matSub]
  ipra_scope [i,j] sh Δ shifting [A,B,k]
  have r := localPack_at k' A' hp hi hj
  ipra_rw [e] at r using [subst_entry]
  have a := agreement_of_scalar_residue_eq hp (integralRect_at ha hi hj) (integralRect_at hb hi hj)
    (r.eqSymm.eqTrans (localPack_at k' B' hp hi hj))
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (matSub_at _ _ _ _ _ _ hi hj))
    (atLeast_of_sDivisible hp a)

theorem modAt_iff_localPack_eq (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m d) (hb : Γ ⊢[PRAAx] integralRect p B m d) :
    Γ ⊢[PRAAx] Fm.iff (modAt p k A B m d) (localPack p k m d A ≐ localPack p k m d B) :=
  .andI (.impI (localPack_eq_of_modAt hp.wk ha.wk hb.wk Prf.hyp0))
    (.impI (modAt_of_localPack_eq hp.wk ha.wk hb.wk Prf.hyp0))

#print axioms localPack_eq_of_modAt
#print axioms modAt_of_localPack_eq
#print axioms modAt_iff_localPack_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
