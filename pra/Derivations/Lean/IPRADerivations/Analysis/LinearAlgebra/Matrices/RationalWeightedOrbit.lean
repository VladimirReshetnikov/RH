import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Foundations.BoundedInductTactic

/-! # A weighted geometric sum for a rational matrix action

For an m by k matrix X, the i-term sum is
Uᵢ = ∑_{j<i} W^(i−j) T^j X. Computing it as T Uᵢ₋₁ + W^i X
keeps every intermediate matrix integral when T and X are integral.
Telescoping gives T Uᵢ + W^(i+1) X = W (Uᵢ + T^i X). -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm
  matAdd_zero_left zeroMat subst_zeroMat matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalIntegralBlocks (integerRect subst_integerRect integer_zero integer_add integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_right scaleMat_add)
open RationalSignedInteger (natCode subst_natCode natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightedStart : PTm 1 :=
  zeroMat (fstT (fstT (var 0))) (sndT (fstT (var 0)))

private def weightedNext : PTm 3 :=
  let m := fstT (fstT (var 2))
  let k := sndT (fstT (var 2))
  let z := sndT (var 2)
  let T := fstT (fstT z)
  let X := sndT (fstT z)
  let W := sndT z
  matAdd (matMul T (var 1) m m k) (scaleMat (natCode (pw W (succ (var 0)))) X m k) m k

def weightedOrbit (T X m k W i : PTm n) :=
  ap2 (rec2 weightedStart weightedNext) i (pairT (pairT m k) (pairT (pairT T X) W))
ipra_subst weightedOrbit

theorem weighted_orbit_zero (T X m k W : PTm n) :
    Γ ⊢[PRAAx] weightedOrbit T X m k W zero ≐ zeroMat m k := by
  ipra_eval [weightedOrbit,weightedStart,subst_zeroMat]

theorem weighted_orbit_succ (T X m k W i : PTm n) :
    Γ ⊢[PRAAx] weightedOrbit T X m k W (succ i) ≐
      matAdd (matMul T (weightedOrbit T X m k W i) m m k)
        (scaleMat (natCode (pw W (succ i))) X m k) m k := by
  ipra_eval [weightedOrbit,weightedNext,subst_matAdd,subst_matMul,subst_scaleMat,subst_natCode,pw]

theorem weighted_orbit_integer (W i : PTm n) {T X m k : PTm n}
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integerRect X m k) :
    Γ ⊢[PRAAx] integerRect (weightedOrbit T X m k W i) m k := by
  ipra_binduct i using [subst_integerRect,subst_weightedOrbit]
  · ipra_rw [weighted_orbit_zero] using [subst_integerRect]
    exact integer_zero _ _
  · ipra_step [ih] with [ht,hx] using [subst_integerRect,subst_weightedOrbit]
    ipra_rw [weighted_orbit_succ] using [subst_integerRect]
    exact integer_add (integer_mul ht ih) (RationalImageTransport.integer_scale _ hx)

theorem scale_power_succ (W i X m k : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw W (succ i))) X m k)
      (scaleMat (natCode W) (scaleMat (natCode (pw W i)) X m k) m k) m k := by
  refine matEq_symm (matEq_trans (scaleMat_scaleMat _ _ _ _ _) ?_)
  exact scaleMat_congr_matEq (rationalEq_of_eq ((natCode_multiply _ _).eqTrans
    (natCode_congr ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)))) (matEq_refl _ _ _)

private theorem weighted_step (T X m k W i : PTm n)
    (ih : Γ ⊢[PRAAx] matEq
      (matAdd (matMul T (weightedOrbit T X m k W i) m m k)
        (scaleMat (natCode (pw W (succ i))) X m k) m k)
      (scaleMat (natCode W) (matAdd (weightedOrbit T X m k W i)
        (matMul (power T m i) X m m k) m k) m k) m k) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul T (weightedOrbit T X m k W (succ i)) m m k)
        (scaleMat (natCode (pw W (succ (succ i)))) X m k) m k)
      (scaleMat (natCode W) (matAdd (weightedOrbit T X m k W (succ i))
        (matMul (power T m (succ i)) X m m k) m k) m k) m k := by
  ipra_rw* [weighted_orbit_succ,power_succ] using [subst_matEq,subst_matAdd,subst_matMul,subst_scaleMat]
  refine matEq_trans (matAdd_congr_matEq
    (matEq_trans (matMul_congr_right T m m k ih) (scaleMat_mul_left _ _ _ _ _ _))
    (scale_power_succ _ _ _ _ _)) ?_
  refine matEq_trans (matEq_symm (scaleMat_add _ _ _ _ _)) ?_
  refine scaleMat_congr_matEq (rationalEq_refl _) ?_
  refine matEq_trans (matAdd_congr_matEq (matMul_add_right _ _ _ _ _ _) (matEq_refl _ _ _)) ?_
  refine matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans ?_ (matEq_symm (matAdd_assoc _ _ _ _ _)))
  exact matAdd_congr_matEq (matEq_refl _ _ _) (matEq_trans (matAdd_comm _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (matMul_assoc _ _ _ _ _ _ _))))

theorem weighted_geometric (T X m k W i : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul T (weightedOrbit T X m k W i) m m k)
        (scaleMat (natCode (pw W (succ i))) X m k) m k)
      (scaleMat (natCode W) (matAdd (weightedOrbit T X m k W i)
        (matMul (power T m i) X m m k) m k) m k) m k := by
  ipra_binduct i using [subst_matEq,subst_matAdd,subst_matMul,subst_weightedOrbit,subst_scaleMat,
    subst_natCode,pw,subst_power]
  · ipra_rw* [weighted_orbit_zero,power_zero] using [subst_matEq,subst_matAdd,subst_matMul,subst_scaleMat]
    refine matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matEq_refl _ _ _)) ?_
    refine matEq_trans (matAdd_zero_left _ _ _) ?_
    exact scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr (pw_one W)))
      (matEq_symm (matEq_trans (matAdd_zero_left _ _ _) (matMul_id_left _ _ _)))
  · ipra_step [ih]
    exact weighted_step _ _ _ _ _ _ ih

theorem weighted_periodic (T X m k W i : PTm n)
    (period : Γ ⊢[PRAAx] matEq (matMul (power T m i) X m m k) X m k) :
    Γ ⊢[PRAAx] matEq
      (matAdd (matMul T (weightedOrbit T X m k W i) m m k)
        (scaleMat (natCode (pw W (succ i))) X m k) m k)
      (scaleMat (natCode W) (matAdd (weightedOrbit T X m k W i) X m k) m k) m k :=
  matEq_trans (weighted_geometric T X m k W i)
    (scaleMat_congr_matEq (rationalEq_refl _) (matAdd_congr_matEq (matEq_refl _ _ _) period))

#print axioms subst_weightedOrbit
#print axioms weighted_orbit_zero
#print axioms weighted_orbit_succ
#print axioms weighted_orbit_integer
#print axioms scale_power_succ
#print axioms weighted_geometric
#print axioms weighted_periodic

end LeanProofs.IPRA.Analysis.RationalCyclicAction
