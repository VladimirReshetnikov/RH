import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionPreimage

/-! # A periodic integral action preserves ideal index

If S T = I and K is the preimage of L along T, then T K = L Y
for an integral Y. Taking weights in K = S (L Y) proves the
reverse divisibility to the general preimage bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (weight_mul weight_factor)
open RationalCyclicProduct (back_right)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLatticePreimage (basis)
open RationalMatrixAlgebra (identityMat matEq matEq_symm matEq_trans matMul
  matMul_congr_right matMul_inverse_pair_left)

theorem preimage_weight {n : ℕ} {Γ : List (Fm PTm n)} {L d S T : PTm n}
    (il : Γ ⊢[PRAAx] integerRect L d d) (pl : Γ ⊢[PRAAx] le one (weight L d))
    (is' : Γ ⊢[PRAAx] integerRect S d d) (it : Γ ⊢[PRAAx] integerRect T d d)
    (inv : Γ ⊢[PRAAx] matEq (matMul S T d d d) (identityMat d) d d) :
    Γ ⊢[PRAAx] weight (basis L T d d) d ≐ weight L d := by
  ipra_rcases RationalLatticePreimage.spec it il pl as ⟨ik,_,iy,eq,dv,_⟩
  have prod := weight_factor is' (integer_mul il iy) ik
    (matEq_trans (matMul_congr_right S d d d (matEq_symm eq))
      (matMul_inverse_pair_left _ d inv))
  exact dvd_antisymm dv (dvd_trans_all (dvd_of_multiple (weight_mul il iy).eqSymm)
    (dvd_of_multiple (prod.eqSymm.eqTrans (mul_comm _ _))))

theorem PeriodicAction.action_weight {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L : PTm 1}
    (t : PeriodicAction M x p S n) (a : fullIdeal p.E L p.d ∈ theory M x) :
    (weight (actionIdeal p S n L) p.d ≐ weight L p.d) ∈ theory M x := by
  ipra_derive [a,is' := t.integral,it := t.inverse_integral,hn := t.positive,per := t.period]
  exact preimage_weight a.andE₁ a.andE₂.andE₁ is' it (back_right hn per)

#print axioms preimage_weight
#print axioms PeriodicAction.action_weight

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
