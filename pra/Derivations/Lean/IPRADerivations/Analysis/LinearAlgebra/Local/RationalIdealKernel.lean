import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData

/-! # A sublattice defined by one multiplication congruence

Inside an ideal A, restrict to columns X for which TX belongs to mA.
The integral action of T on the coordinates of A turns this into a
congruence for an ordinary square matrix. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn columns_of_factor chain_full level_full)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (basis subst_basis)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m X Y : PTm n}

def idealKernel (E A d T m : PTm n) :=
  matMul A (basis (idealAction E A d T) d d m) d d d

ipra_subst idealKernel {k} [subst_matMul,subst_basis,subst_idealAction]

theorem action_data (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one) :
    let W := idealAction E A d T
    Γ ⊢[PRAAx] integerRect W d d ⋏ matEq (matMul A W d d d) (multiplied E A d T) d d :=
  ideal_action ord.andE₁.andE₁ ord.andE₂.andE₁ a.andE₁ a.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ a.andE₂.andE₂ it

theorem action_coords (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (eq : Γ ⊢[PRAAx] matEq X (matMul A Y d d one) d one) :
    let W := idealAction E A d T
    Γ ⊢[PRAAx] matEq (algMul E d T X) (matMul A (matMul W Y d d one) d d one) d one := by
  have act := action_data ord a it
  exact ipra_chain matEq_trans [matMul_congr_right (regRep E d T) d d one eq,
    matEq_symm (matMul_assoc (regRep E d T) A Y d d d one),
    matEq_symm (matMul_replace_left Y one act.andE₂)]

theorem kernel_data (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    let K := idealKernel E A d T m
    Γ ⊢[PRAAx] integerRect K d d ⋏ le one (weight K d) ⋏ columnsIn A K d d := by
  have k := level_full (action_data ord a it).andE₁ hm
  have g := chain_full a.andE₁ a.andE₂.andE₁ k.andE₁ k.andE₂
  exact ipra_and [g.andE₁,g.andE₂,columns_of_factor a.andE₁ a.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ g.andE₁ k.andE₁ (matEq_refl _ _ _)]

#print axioms subst_idealKernel
#print axioms action_data
#print axioms action_coords
#print axioms kernel_data

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
