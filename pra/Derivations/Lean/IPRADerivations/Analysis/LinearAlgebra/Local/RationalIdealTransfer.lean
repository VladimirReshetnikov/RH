import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeActionTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableLattice

/-! # Stability of a homothetic lattice

Each basis action commutes with multiplication by X. Its integral
coordinate matrix therefore transfers from A to B using the two
changes of generators between L(X)B and bA. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (sameLattice subst_sameLattice columnsIn subst_columnsIn
  columns_of_factor action_transfer)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerRect subst_integerRect
  integer_regular integer_mul)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_comm isCommRatAlg
  subst_isCommRatAlg stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e A B d X b U V j : PTm n}

theorem transfer_basis_action (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (px : Γ ⊢[PRAAx] le one (norm E d X))
    (span : Γ ⊢[PRAAx] sameLattice (matMul (regRep E d X) B d d d)
      (scaleMat (natCode b) A d d) d U V)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] columnsIn B (matMul (basisAction E d j) B d d d) d d := by
  have act := stable_factor base ia nz stable hj
  have h := action_transfer px (regRep_comm E e d X (stdCol d j) comm) span act.andE₁ act.andE₂
  exact columns_of_factor ib pb hd (integer_mul (integer_regular base (integer_standard hj)) ib)
    h.andE₁ h.andE₂

theorem transfer_stable (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (px : Γ ⊢[PRAAx] le one (norm E d X))
    (span : Γ ⊢[PRAAx] sameLattice (matMul (regRep E d X) B d d d)
      (scaleMat (natCode b) A d d) d U V) :
    Γ ⊢[PRAAx] stableLattice E B d := by
  unfold stableLattice
  ipra_enter [hj] with [comm,base,ia,nz,hd,stable,ib,pb,px,span] using [subst_isCommRatAlg,
    subst_integerBasis,subst_integerRect,subst_weight,subst_stableLattice,subst_norm,
    subst_sameLattice,subst_matMul,subst_regRep,subst_scaleMat,subst_natCode,subst_columnsIn,
    subst_basisAction]
  exact transfer_basis_action comm base ia nz hd stable ib pb px span hj

#print axioms transfer_basis_action
#print axioms transfer_stable

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
