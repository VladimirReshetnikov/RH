import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetInvariant
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugate


/-! # One simultaneous step for a pair of coset labels -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj)
open RationalSingleRestriction (basis subst_basis)
open RationalCyclicLift (gen coeff tail subst_gen subst_coeff subst_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}
variable {a b u v : PTm n}

theorem column (iw : Γ ⊢[PRAAx] integerRect W one p) (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X p one) :
    let S := basis W p M
    Γ ⊢[PRAAx] lt (residue W p M X) (weight S p) ⋏ integerRect (remaining W p M X) p one ⋏
      matEq X (matAdd (term (gen W p M) (residue W p M X) p)
        (matMul S (remaining W p M X) p p one) p one) p one := by
  intro S
  have ker := (RationalSingleRestriction.solve iw hm).andE₁
  have is' : Γ ⊢[PRAAx] integerMatrix S p := ker.andE₂.andE₁
  have nz := (RationalKernelProduct.regular hm ker).andE₂
  have dec := RationalCyclicLift.decompose iw hm ix
  ipra_rcases dec as ⟨ig,ic,it,eq⟩
  exact extract (d := weight S p) nz (RationalIntegralAdjugate.integral is' nz)
    (RationalIntegralAdjugate.right is' nz) ig ic it eq

theorem extend_lt {i j : PTm n} (is' : Γ ⊢[PRAAx] integerRect S p p)
    (it : Γ ⊢[PRAAx] integerRect T p p) (hi : Γ ⊢[PRAAx] lt i (weight S p))
    (hj : Γ ⊢[PRAAx] lt j (weight T p)) :
    Γ ⊢[PRAAx] lt (weight T p*i+j) (weight (matMul S T p p p) p) :=
  lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (weight_mul is' it) (Order.mul_add_lt_mul hi hj)

theorem extend (iw : Γ ⊢[PRAAx] integerRect W one p) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] valid X Y S p a b) :
    Γ ⊢[PRAAx] valid X Y (matMul S (basis W p M) p p p) p (append W p M a) (append W p M b) := by
  unfold valid reduced at h
  ipra_rcases h as ⟨is',⟨ha,ix⟩,⟨hb,iy⟩,same⟩
  have t := (RationalSingleRestriction.solve iw hm).andE₁.andE₂.andE₁
  have l := column iw hm ix
  have r := column iw hm iy
  refine pack (integer_mul is' t) (extend_lt is' t ha l.andE₁) l.andE₂.andE₁
    (extend_lt is' t hb r.andE₁) r.andE₂.andE₁ ?_
  ipra_enter [e] with [same,l,r]
  have eq := euclid_unique e l.andE₁ r.andE₁
  have diff := step_difference l.andE₂.andE₂ r.andE₂.andE₂ eq.andE₂
  exact matEq_trans (same.impE eq.andE₁) (matEq_trans (matMul_congr_right S p p one diff)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

#print axioms column
#print axioms extend

end LeanProofs.IPRA.Analysis.RationalCosetCode
