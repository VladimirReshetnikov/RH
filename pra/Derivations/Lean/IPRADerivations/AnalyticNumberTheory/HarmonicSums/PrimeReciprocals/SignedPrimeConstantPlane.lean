import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionPlaneFees
import IPRADerivations.Foundations.SignedIncidence

/-! # The exact plane charge for a constant pair of integer readings

Both inner sums collapse. The first is the number of main pairs
times one entry charge. The other is the reference valuation times
the number of ramified pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Foundations.SignedIncidence (constant_sum)
open FactorVector (subst_val)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def planeCharge (ℓ Q T c C D h k : PTm n) :=
  ZT.ofNat h * entryCharge ℓ Q T c (succ C) (succ D) + ZT.ofNat (k * val ℓ T)

private theorem read_shift (C : PTm 1) (i x : PTm n) :
    inst2 (succ (Syn.shift C)) i x = succ (scalarAt C x) := by
  unfold inst2 scalarAt
  rw [PTm.subst_succ,Syn.subst_shift]
  congr 2
  funext j
  fin_cases j
  rfl

theorem constant_main (Q T c C D h : PTm 1) (ℓ x : PTm n) :
    let R := chargeBody Q T c (Syn.shift C) (Syn.shift D)
    let E := entryCharge ℓ (scalarAt Q x) (scalarAt T x) (scalarAt c x)
      (succ (scalarAt C x)) (succ (scalarAt D x))
    ZT.toZ Γ ((columnSum R h).val ℓ x) = ZT.toZ Γ (ZT.ofNat (scalarAt h x) * E) := by
  intro R E
  rw [column_at,ZT.toZ_mul]
  apply constant_sum
  ipra_enter [_hi] using [subst_pairT]
  apply ZT.derive
  unfold E R
  rw [ZT.toZ_eq (charge_read Q T c _ _ _ _ _),read_shift,read_shift]
  simp only [entryCharge,ZT.subst_ofNat,ZT.subst_add,ZT.subst_mul,ZT.subst_sub,subst_val,
    PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,subst_scalarAt,one,two]

theorem constant_reference (T k : PTm 1) (ℓ x : PTm n) :
    ZT.toZ Γ ((columnSum (referenceBody T) k).val ℓ x) =
      ZT.toZ Γ (ZT.ofNat (scalarAt k x * val ℓ (scalarAt T x))) := by
  rw [column_at]
  refine (constant_sum (K := ZT.ofNat (val ℓ (scalarAt T x))) ?_).trans ?_
  · ipra_enter [_hi] using [subst_pairT,ZT.subst_ofNat,subst_val,subst_scalarAt]
    exact reference_read _ _ _ _
  · simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul]

theorem constant_plane (Q T c C D h k : PTm 1) (ℓ x : PTm n) :
    let F := planeFees Q T c (Syn.shift C) (Syn.shift D) h k
    ZT.toZ Γ (F.val ℓ x) = ZT.toZ Γ (planeCharge ℓ (scalarAt Q x) (scalarAt T x)
      (scalarAt c x) (scalarAt C x) (scalarAt D x) (scalarAt h x) (scalarAt k x)) := by
  intro F
  unfold F planeFees planeCharge
  rw [ZT.toZ_eq (combine_at _ _ _ _ _),ZT.toZ_add,ZT.toZ_mul,constant_main,constant_reference]
  rw [ZT.toZ_add]
  simp [ZT.toZ_ofNat,scalarAt]

theorem double_plane (Q T c C D h k : PTm 1) (ℓ x : PTm n) :
    let F := planeFees Q T c (Syn.shift C) (Syn.shift D) h k
    ZT.toZ Γ ((combine F F one).val ℓ x) = ZT.toZ Γ (ZT.ofNat two *
      planeCharge ℓ (scalarAt Q x) (scalarAt T x) (scalarAt c x) (scalarAt C x)
        (scalarAt D x) (scalarAt h x) (scalarAt k x)) := by
  intro F
  rw [ZT.toZ_eq (combine_at F F one _ _),ZT.toZ_add,ZT.toZ_mul]
  unfold F
  rw [constant_plane,ZT.toZ_mul]
  simp only [ZT.toZ_ofNat,scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  ipra_simps
  ring

#print axioms constant_main
#print axioms constant_reference
#print axioms constant_plane
#print axioms double_plane

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
