import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvesterCompression
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPlaneBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalPrecision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalShear

/-! # Reading a lifted rectangular label in the residue basis

Packing I + (B Z) U commutes with forming both products and adding the
identity. If Z lifts the parameter R, the packed result is the standard
block shear with that same parameter in the basis determined by the plane. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect integralRect_identityMat integralRect_matMul)
open RationalRadicalConjugacy (embed)
open RationalSlicedFrame (plane)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k t A m b r B C D U R Z : PTm n}

theorem localPack_shear_embed (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (iz : Γ ⊢[PRAAx] integralRect p Z b r) :
    Γ ⊢[PRAAx] localPack p t m m (RationalRadicalConjugacy.shear (embed B U Z m b r) m) ≐
      add (pw p t) m m (unit (pw p t) m)
        (mul (pw p t) m r m (mul (pw p t) m b r (localPack p t m b B) (localPack p t b r Z))
          (localPack p t r m U)) := by
  have bz := integralRect_matMul _ _ _ _ _ _ hp ib iz
  have bzU := integralRect_matMul _ _ _ _ _ _ hp bz iu
  refine (localPack_add t hp (integralRect_identityMat p m hp) bzU).eqTrans ?_
  exact add_eq _ _ _ (localPack_identity m hp ht) ((localPack_mul t hp bz iu).eqTrans
    (mul_eq _ _ _ _ (localPack_mul t hp ib iz) (.eqRefl _)))

theorem localPack_frameLabel (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] m ≐ b+r)
    (f : Γ ⊢[PRAAx] plane p e k A m b r B C D U) (hr : Γ ⊢[PRAAx] lt R (size p b r)) :
    Γ ⊢[PRAAx] localPack p one m m
      (RationalRadicalConjugacy.shear (embed B U (rationalLift p b r R) m b r) m) ≐
      conjugate p m (horizontal p m b (localPack p one m b B) (localPack p one m r D))
        (vertical p b r m (localPack p one b m C) (localPack p one r m U))
        (blockShear p m b r R) := by
  have basis := localPack_plane_basis hp hm f
  dsimp only [plane] at f
  ipra_obtain ⟨ib,_,_,iu,_⟩ := f
  have read := localPack_rationalLift p one b r R hp
  ipra_rw [Common.pw_one p] at read using [subst_changeBase]
  have lift := read.eqTrans (changeBase_self (le_trans Common.one_le_two hp.andE₁) hr)
  have q := localPack_shear_embed hp (le_refl one) ib iu (integral_rationalLift p b r R hp)
  ipra_rw [Common.pw_one p,lift] at q using [subst_add,subst_unit,subst_mul]
  exact q.eqTrans (conjugate_blockShear hp.andE₁ hm (localPack_one_lt m b B hp)
    (localPack_one_lt r m U hp) basis hr).eqSymm

#print axioms localPack_shear_embed
#print axioms localPack_frameLabel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
