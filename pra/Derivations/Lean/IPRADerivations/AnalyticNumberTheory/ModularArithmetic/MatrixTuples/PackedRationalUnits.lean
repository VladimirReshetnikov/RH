import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalProduct

/-! # Units and powers of local rational matrices at positive precision

Packing preserves the identity. An integral inverse thus gives an
inverse of the packed matrix, and arbitrary natural powers reduce
by the same left multiplication recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_eqb integralRect
  subst_integralRect integralRect_identityMat integralRect_matMul unimodular)
open RationalPrimeDivisibility (subst_scalarResidue scalar_residue_nat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m A B R : PTm n}

theorem localPack_identity (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] localPack p k m m (identityMat m) ≐ unit (pw p k) m := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have h := le_trans Common.one_le_two hq
  refine ext h (localPack_lt _ _ _ _ hp) (unit_lt _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hq] using [Fermat.subst_prime,subst_entry,subst_localPack,
    subst_identityMat,subst_unit,subst_ap2]
  refine ipra_chain [localPack_at _ _ hp hi hj, ?_, ← unit_at hq hi hj]
  ipra_rw [identityMat_eqb hi hj] using [subst_scalarResidue]
  exact (scalar_residue_nat _ _ _ hp (lt_of_le_of_lt (Common.eqb_le_one _ _) hq)).eqTrans
    (eqb_comm _ _)

theorem localPack_right_inverse (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hu : Γ ⊢[PRAAx] unimodular p B R m) :
    Γ ⊢[PRAAx] mul (pw p k) m m m (localPack p k m m B) (localPack p k m m R) ≐
      unit (pw p k) m := by
  ipra_obtain ⟨hb,hr,br,_rb⟩ := hu
  exact ipra_chain [← localPack_mul k hp hb hr,
    localPack_congr k hp (integralRect_matMul _ _ _ _ _ _ hp hb hr)
      (integralRect_identityMat _ _ hp) br, localPack_identity m hp hk]

theorem localPack_power (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] localPack p k m m (power A m i) ≐
      matrixPower (pw p k) m (localPack p k m m A) i := by
  ipra_induct i using [subst_localPack,subst_power,subst_matrixPower]
  · ipra_rw [power_zero,matrixPower_zero] using [subst_localPack]
    exact localPack_identity m hp hk
  ipra_step [ih] with [hp,hk,ha] using [Fermat.subst_prime,subst_integralRect,subst_ap2,
    subst_localPack,subst_power,subst_matrixPower]
  ipra_rw [power_succ,matrixPower_succ] using [subst_localPack]
  exact (localPack_mul _ hp ha (power_integral _ _ _ _ hp ha)).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) ih)

#print axioms localPack_identity
#print axioms localPack_right_inverse
#print axioms localPack_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
