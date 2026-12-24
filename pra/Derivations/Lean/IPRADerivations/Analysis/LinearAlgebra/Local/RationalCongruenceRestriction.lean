import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelWitness

/-! # Restricting a lattice by one linear congruence

For a column X = B Y, the equation W X = C Z is a level condition
on Y for the matrix W B. Its kernel basis therefore gives the new
lattice in the coordinates of B. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalBorderScale (border)
open RationalCoprimeResidue (weight_border)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul integer_border)
open RationalKernelProduct (scalar_rows)
open RationalLevelBasis (basis subst_basis)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B W d C X : PTm n}

def restriction (B W d C : PTm n) :=
  matMul B (basis (matMul W B d d d) d d C) d d d

ipra_subst restriction [subst_matMul,subst_basis]

theorem restriction_full (ib : Γ ⊢[PRAAx] integerRect B d d)
    (pb : Γ ⊢[PRAAx] le one (weight B d)) (iw : Γ ⊢[PRAAx] integerRect W d d)
    (hc : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] integerRect (restriction B W d C) d d ⋏ le one (weight (restriction B W d C) d) := by
  have k := level_full (integer_mul iw ib) hc
  exact chain_full ib pb k.andE₁ k.andE₂

theorem restriction_iff (ib : Γ ⊢[PRAAx] integerRect B d d)
    (pb : Γ ⊢[PRAAx] le one (weight B d)) (iw : Γ ⊢[PRAAx] integerRect W d d)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (restriction B W d C) d X)
      (latticeMem B d X ⋏ latticeMem (border C d) d (matMul W X d d one)) := by
  have f := integer_mul iw ib
  have k := level_full f hc
  have ic := integer_border (Γ := Γ) C d
  have pc := le_congr (.eqRefl one) (weight_border C d).eqSymm (pw_one_le hc d)
  have iz := integer_mul iw ix
  refine .iffI ?_ ?_
  · ipra_enter [h] with [ib,pb,hc,hd,ix,f,k,ic,pc,iz]
    have m := chain_member ib pb k.andE₁ k.andE₂ hd ix h
    have y := product_of_code_zero ib pb ix m.andE₁
    have z := level_witness f hc y.andE₁ m.andE₂
    refine .andI m.andE₁ (code_zero_of_product ic pc hd iz z.andE₁ ?_)
    exact ipra_chain matEq_trans [matMul_congr_right W d d one y.andE₂,
      matEq_symm (matMul_assoc W B _ d d d one), z.andE₂, matEq_symm (scalar_rows C _ one d)]
  · ipra_enter [h] with [ib,pb,hc,hd,ix,f,k,ic,pc,iz]
    have y := product_of_code_zero ib pb ix h.andE₁
    have z := product_of_code_zero ic pc iz h.andE₂
    refine member_of_chain ib pb k.andE₁ k.andE₂ hd ix y.andE₁
      (level_member f hc hd y.andE₁ z.andE₁ ?_) y.andE₂
    exact ipra_chain matEq_trans [matMul_assoc W B _ d d d one,
      matMul_congr_right W d d one (matEq_symm y.andE₂), z.andE₂, scalar_rows C _ one d]

#print axioms subst_restriction
#print axioms restriction_full
#print axioms restriction_iff

end LeanProofs.IPRA.Analysis.RationalCosetCode
