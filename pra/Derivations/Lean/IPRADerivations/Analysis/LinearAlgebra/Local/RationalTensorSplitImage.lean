import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitResidueImage

/-! # Split images are preserved by Kronecker products

Taking one of the two splittings to be the identity permits a
ramified factor on either side of a tensor product. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq matKron_id
  integralRect_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S P J D h k T Q U V m r : PTm n}

theorem split_identity (m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let I := identityMat m
    Γ ⊢[PRAAx] splitImage p I I I I m m := by
  dsimp only
  have id := integralRect_identityMat p m hp
  exact ipra_and [id,id,id,id,
    matEq_trans (matMul_id_left _ _ _) (matMul_id_left _ _ _),
    eqAt hp (matEq_symm (matEq_trans (matMul_id_right _ _ _) (matMul_id_left _ _ _)))]

theorem split_tensor (hp : Γ ⊢[PRAAx] prime p)
    (l : Γ ⊢[PRAAx] splitImage p S P J D h k) (s : Γ ⊢[PRAAx] splitImage p T Q U V m r) :
    Γ ⊢[PRAAx] splitImage p (matKron S T h h m m) (matKron P Q k h r m)
      (matKron J U h k m r) (matKron D V k h r m) (h*m) (k*r) := by
  unfold splitImage at l s ⊢
  dsimp only at l s ⊢
  ipra_rcases l as ⟨is,ip,ij,id,ld,ls⟩
  ipra_rcases s as ⟨it,iq,iu,iv,vd,vs⟩
  refine .andI (integralRect_matKron _ _ _ _ _ _ _ hp is it)
    (.andI (integralRect_matKron _ _ _ _ _ _ _ hp ip iq)
      (.andI (integralRect_matKron _ _ _ _ _ _ _ hp ij iu)
        (.andI (integralRect_matKron _ _ _ _ _ _ _ hp id iv) (.andI ?_ ?_))))
  · exact ipra_chain matEq_trans [
      matMul_congr_right _ _ _ _ (matMul_matKron _ _ _ _ _ _ _ _ _ _),
      matMul_matKron _ _ _ _ _ _ _ _ _ _,matKron_congr_matEq ld vd,matKron_id _ _]
  · have ic := integralRect_matMul _ _ _ _ _ _ hp is ij
    have diff := kronAt hp ls vs (integralRect_matMul _ _ _ _ _ _ hp ic ip) it
    refine transAt hp diff (eqAt hp (matEq_symm ?_))
    exact matEq_trans (matMul_congr_left _ _ _ _ (matMul_matKron _ _ _ _ _ _ _ _ _ _))
      (matMul_matKron _ _ _ _ _ _ _ _ _ _)

#print axioms split_identity
#print axioms split_tensor

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
