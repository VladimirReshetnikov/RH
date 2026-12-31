import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueCandidates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal

/-! # Comparing with an arbitrary nonzero multiple

Use the key of U as an address. Decoding can change the integral
representative, but the product keeps its residue and kernel index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_regular)
open RationalLatticeBox (readRect_integer readRect_key rectKey rectKey_lt rectKey_mul_left)
open RationalMatrixAlgebra (identityMat)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D Z p T U : PTm n}

theorem residue_trial (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] le one p) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (it : Γ ⊢[PRAAx] integerRect T d one)
    (key : Γ ⊢[PRAAx] rectKey T d one p ≐ rectKey (algMul E d Z U) d one p)
    (off : Γ ⊢[PRAAx] neg (latticeMem (border p d) d T)) :
    let j := rectKey U d one p
    let V := residueCandidate E d p Z j
    Γ ⊢[PRAAx] neg (residueFlag V d p ≐ zero) ⋏
      (kernelDegree E (identityMat d) d V p ≐ kernelDegree E (identityMat d) d T p) := by
  intro j V
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have ir := readRect_integer (Γ := Γ) p d one j
  have ic := integer_product base iz ir
  have same := (rectKey_mul_left hp (integer_regular base iz) ir iu
    (readRect_key hp (rectKey_lt U d one hp))).eqTrans key.eqSymm
  refine .andI ((residueFlag_iff hd hp ic).iffMpr ?_)
    (kernel_degree_residue ord (order_ideal ord) hp ic it same)
  exact .impI (off.wk.impE (residue_equal hd.wk hp.wk ic.wk it.wk same.eqSymm.wk Prf.hyp0))

#print axioms residue_trial

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
