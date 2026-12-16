import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSourceResidue

/-! # Both directions of an integral source isometry reduce into the stabilizer -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open RationalSplitColumn (extend extend_integer extend_compose extend_product subst_extend
  respects respects_identity)

open RationalSplitColumn (CosetTable)
variable {K L : PTm n}

theorem stabilizes_inverse (hm : Γ ⊢[PRAAx] le one M)
    (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (l : Γ ⊢[PRAAx] matchesType G J A K M q h) (r : Γ ⊢[PRAAx] matchesType G J B L M q h)
    (c : Γ ⊢[PRAAx] CosetTable.inverse A B K L X Y Z q t h) :
    Γ ⊢[PRAAx] stabilizes G J Z X M q t h ⋏ stabilizes G J Z Y M q t h := by
  unfold CosetTable.inverse at c
  ipra_rcases c as ⟨f,g,xy,yx⟩
  have x := f.andE₁
  have y := g.andE₁
  have u := inverse_of_twoSided hm x y (twoSided_of_eq hm x y xy yx)
  have v := inverse_of_twoSided hm y x (twoSided_of_eq hm y x yx xy)
  exact .andI (stabilizes_change hm w l r u f) (stabilizes_change hm w r l v g)

#print axioms stabilizes_inverse

end LeanProofs.IPRA.Analysis.RationalLatticeBox
