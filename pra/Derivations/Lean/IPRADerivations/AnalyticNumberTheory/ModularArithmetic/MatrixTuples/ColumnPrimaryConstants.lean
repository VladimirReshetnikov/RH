import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryLabels
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ResidueFibers
import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalConstant

/-! # Cancellation by constant coefficient for the primary labels

For each label (e,w) take the constant coefficient of the (N/e)-th
power of its monic polynomial. Summing the signed weights of all labels
with a specified resulting coefficient gives zero whenever N > 1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open GRH.WordField (valid subst_valid generator subst_generator size subst_size first_valid cyclic
  normIndex_lower normIndex_size pos size_pos)
open GRH.WordField.Minimal (degreeCode lowerCode relation_at powerConstant subst_powerConstant
  full_constant)
open GRH.WordField.Monic (constant_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N H g : PTm n}

def coefficientCode (D W : PTm 2) : PTm 2 :=
  powerConstant (fstT (fstT (var 1))) (sndT (fstT (var 1))) D W

theorem coefficient_at (D W : PTm 2) (p N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coefficientCode D W) i (data p N z) ≐
      powerConstant p N (inst2 D i (data p N z)) (inst2 W i (data p N z)) := by
  unfold data inst2 coefficientCode
  simp only [subst_powerConstant,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [fst_pair,fst_pair,snd_pair] using [subst_powerConstant]

theorem coefficient_test (h : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g)
    (i j : PTm n) :
    let a := coefficientCode degreeCode lowerCode
    let x := data p N (pairT H g)
    Γ ⊢[PRAAx] eqb (inst2 a i x) (inst2 a j x) ≐
      eqb (rem i (monus p one)) (rem j (monus p one)) := by
  refine (Common.congrEqb (coefficient_at _ _ _ _ _ _) (coefficient_at _ _ _ _ _ _)).eqTrans ?_
  exact (Common.congrEqb (full_constant (relation_at h g i)).eqSymm
    (full_constant (relation_at h g j)).eqSymm).eqTrans (constant_residue h hg i j)

theorem coefficient_fiber (h : Γ ⊢[PRAAx] valid p N H) (hg : Γ ⊢[PRAAx] generator p N H g)
    (hn : Γ ⊢[PRAAx] le two N) (y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (Ramanujan.fiber (coefficientCode degreeCode lowerCode)
      (size p N) (data p N (pairT H g)) y) (ZT.ofNat zero) := by
  refine Ramanujan.fiber_zero (Common.pos_of_one_le (size_pos h)) (normIndex_size h)
    (le_trans hn (normIndex_lower (pos h) N)) ?_ _
  unfold Ramanujan.residueFibers Ramanujan.sameFiber
  ipra_enter [_hi,_hj] with [h,hg] using [subst_valid,subst_generator,subst_size,subst_data,subst_inst2]
  exact coefficient_test h hg _ _

theorem canonical_coefficient_fiber (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le two N) (y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (Ramanujan.fiber (coefficientCode degreeCode lowerCode)
      (size p N) (data p N (canonicalData p N)) y) (ZT.ofNat zero) := by
  have h := first_valid hp (le_trans Common.one_le_two hn)
  exact coefficient_fiber h (cyclic h) hn y

#print axioms coefficient_at
#print axioms coefficient_test
#print axioms canonical_coefficient_fiber

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
