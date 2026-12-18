import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaleProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReadoutValuation

/-! # Reading the measured coordinates directly

When the data consist of the measured rows themselves the identity is
a local frame at every prime. Its inverse has nonpositive clearing cost. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalFullRankSolver (full_of_left_inverse leftInverse)
open RationalMatrixAlgebra
open RationalMatrixValuation (globalScale_identity globalScale_lower optimalScale)
open RationalPrimeValuation (value subst_value)
open RationalPrimeValuationOrder (zle_trans zle_congr value_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m : PTm n}

def identityAction : PTm 2 := identityMat (var 1)

def direct (m : PTm n) : Readout n :=
  ⟨identityMat m,identityMat m,identityMat m,identityAction,m⟩

theorem direct_checks (m N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (direct m).checks identityAction p (identityMat m) m m N m := by
  have e := matMul_id_left (Γ := Γ) (identityMat m) m m
  have i := integralRect_identityMat p m hp
  refine .andI (full_of_left_inverse e) (.andI ?_
    (.andI (matEq_symm e) (.andI (matEq_symm e) (.andI i i))))
  dsimp only [direct,integralTranslates]
  ipra_enter [_hi] with [hp] using
    [subst_prime,subst_matEq,subst_matMul,subst_integralRect,subst_identityMat,subst_inst2]
  simp only [identityAction,inst2,subst_identityMat,Syn.subst_var,Matrix.cons_val_one]
  exact .andI (matEq_refl _ _ _) (integralRect_identityMat _ _ hp)

theorem direct_price (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p (leftInverse (direct m).F m m) m m)) (ZT.ofNat zero) := by
  have inv := inverse_le hp hm (direct_checks m one hp) (matMul_id_left _ _ _)
  refine zle_trans inv (zle_congr (ZT.derive rfl) ?_ (globalScale_lower (identityMat m) m m hp).andE₂)
  ipra_rw [globalScale_identity m] using [ZT.eq,subst_value]
  exact (value_one p hp).andE₂

#print axioms direct_checks
#print axioms direct_price

end LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout
