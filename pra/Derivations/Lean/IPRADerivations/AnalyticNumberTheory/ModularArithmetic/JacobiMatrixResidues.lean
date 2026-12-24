import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLeftEigenCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMatrixProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiTranslatedResidue

/-! # Reading the Jacobi product at any split place

At the place u, the translated matrix for v acts on the residue row
by the scalar for [vu] modulo M. The companion also acts by a scalar.
Its actual value is unnecessary for testing membership in the image. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect matEq_refl)
open RationalMatrixValuation (actsLeft subst_actsLeft actsLeft_congr actsLeft_scale actsLeft_rem
  actsLeft_power actsLeft_matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k j h M v u T L m s : PTm n}

namespace TeichmullerWeights

theorem sum_acts_left (F : PTm 2) (N z : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le one k) (hh : Γ ⊢[PRAAx] le one h) (hv : Γ ⊢[PRAAx] le one v)
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hl : Γ ⊢[PRAAx] integralRect q L s m)
    (hit : Γ ⊢[PRAAx] actsLeft q k T L m s (root q k (primitiveSeed q) h)) :
    Γ ⊢[PRAAx] actsLeft q k (matrixSum F N z q v T m) L m s
      (powerSum F N z (liftExponent q k (h*v))) := by
  refine actsLeft_matSum (terms F) (powersOf F) N (params q v T m z)
    (pairT z (liftExponent q k (h*v))) m hq ?_
  ipra_enter [_hi] with [hq,hk,hh,hv,ht,hl,hit] using [Fermat.subst_prime,subst_integralRect,
    subst_actsLeft,subst_inst2,subst_params,subst_root,subst_primitiveSeed,subst_pairT,subst_liftExponent]
  ipra_rw [terms_at,powersOf_at] using [subst_actsLeft]
  exact actsLeft_rem hq hl (weight _ hq hk hh hv)
    (actsLeft_scale _ hq (actsLeft_power _ hq ht hit))

#print axioms sum_acts_left

end TeichmullerWeights

namespace Jacobi

open TeichmullerWeights (root root_residue sum_acts_left)

theorem matrix_residues (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uu : Γ ⊢[PRAAx] gcd u M ≐ one)
    (uv : Γ ⊢[PRAAx] gcd v M ≐ one) (hj : Γ ⊢[PRAAx] neg (dvd M j))
    (ht : Γ ⊢[PRAAx] integralRect q T m m) (hl : Γ ⊢[PRAAx] integralRect q L s m)
    (hit : Γ ⊢[PRAAx] actsLeft q one T L m s (pw (primitiveSeed q) (h*u))) :
    Γ ⊢[PRAAx] actsLeft q one (jacobiMatrix q j v T m) L m s (translatedResidue q h M j v u) ⋏
      actsLeft q one (companionMatrix q j v T m) L m s
        (companionTotal q j (liftExponent q one ((h*u)*v))) := by
  have base : Γ ⊢[PRAAx] actsLeft q one T L m s (root q one (primitiveSeed q) (h*u)) := by
    refine actsLeft_rem hq hl ?_ hit
    ipra_rw [Common.pw_one] using [rem]
    exact (root_residue one _ _ hq).eqSymm
  have hu := Common.one_le_mul _ _ hh (Common.one_le_of_pos (Euler.pos_of_cop hm uu))
  have hv := Common.one_le_of_pos (Euler.pos_of_cop hm uv)
  have rows (F : PTm 2) (N : PTm n) :=
    sum_acts_left F N (pairT q j) hq (le_refl one) hu hv ht hl base
  refine .andI ?_ (actsLeft_congr hq (matEq_refl _ _ _) (companions_power q j _)
    (rows companions (monus q two)))
  refine actsLeft_rem hq hl (a := value q one j ((h*u)*v)) ?_
    (actsLeft_congr hq (matEq_refl _ _ _) (arguments_power q j _) (rows arguments q))
  ipra_rw [Common.pw_one] using [rem]
  exact (translated_residue one hq hh level hm uu uv hj).eqTrans
    (Euler.rem_small hq.andE₁ (translated_residue_lt h M j v u hq)).eqSymm

#print axioms matrix_residues

end Jacobi
end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
