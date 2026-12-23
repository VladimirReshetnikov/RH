import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedInvariantFrames
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearFrame

/-! # Equal images of split residue frames

For two split frames of equal width, it suffices to test whether the residual
projection of the first kills the second. The resulting change of basis is
invertible and preserves any common intertwining condition.
-/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l M V W A d k T B : PTm n}

/-- Zero exactly when the columns of V lie in the image of the frame M. -/
def test (p t l M V : PTm n) :=
  mul p t t l (residual p t l M (frameInverse p t l M)) V

def coordinates (p t l M V : PTm n) :=
  mul p l t l (frameInverse p t l M) V

ipra_subst test [subst_mul,subst_residual,subst_frameInverse]
ipra_subst coordinates [subst_mul,subst_frameInverse]

theorem test_self (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (sm : Γ ⊢[PRAAx] frameTest p t l M ≐ one) :
    Γ ⊢[PRAAx] test p t l M M ≐ zero :=
  residual_kills hp hm (frameInverse_spec sm).andE₂

theorem factor (hp : Γ ⊢[PRAAx] le two p) (hv : Γ ⊢[PRAAx] lt V (size p t l))
    (h : Γ ⊢[PRAAx] test p t l M V ≐ zero) :
    Γ ⊢[PRAAx] mul p t l l M (coordinates p t l M V) ≐ V :=
  residual_factor hp hv h

theorem test_of_factor (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (sm : Γ ⊢[PRAAx] frameTest p t l M ≐ one) (e : Γ ⊢[PRAAx] mul p t l l M A ≐ V) :
    Γ ⊢[PRAAx] test p t l M V ≐ zero := by
  have pos := le_trans Common.one_le_two hp
  exact (mul_eq p t t l (.eqRefl _) e.eqSymm).eqTrans ((mul_assoc _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    ((mul_eq p t l l (test_self hp hm sm) (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ pos)))

theorem test_symm (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (hv : Γ ⊢[PRAAx] lt V (size p t l)) (sv : Γ ⊢[PRAAx] frameTest p t l V ≐ one)
    (e : Γ ⊢[PRAAx] test p t l M V ≐ zero) :
    Γ ⊢[PRAAx] test p t l V M ≐ zero :=
  test_of_factor hp hv sv (recover_factor hp hm
    (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp)) sv (factor hp hv e))

theorem test_trans (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (sm : Γ ⊢[PRAAx] frameTest p t l M ≐ one) (hv : Γ ⊢[PRAAx] lt V (size p t l))
    (hw : Γ ⊢[PRAAx] lt W (size p t l)) (e : Γ ⊢[PRAAx] test p t l M V ≐ zero)
    (f : Γ ⊢[PRAAx] test p t l V W ≐ zero) :
    Γ ⊢[PRAAx] test p t l M W ≐ zero :=
  test_of_factor hp hm sm ((mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (factor hp hv e) (.eqRefl _)).eqTrans (factor hp hw f)))

/-- A bounded frame intertwining T with k copies of B. -/
def member (p t d k T B M : PTm n) :=
  lt M (size p t (d*k)) ⋏ neg (inst2 frameBody M (frameData p t d k T B) ≐ zero)

ipra_subst member [subst_size,subst_inst2,subst_frameData]

theorem compose (hp : Γ ⊢[PRAAx] le two p) (m : Γ ⊢[PRAAx] member p t d k T B M)
    (a : Γ ⊢[PRAAx] member p (d*k) d k (copies p d k B) B A) :
    Γ ⊢[PRAAx] member p t d k T B (mul p t (d*k) (d*k) M A) := by
  have pos := le_trans Common.one_le_two hp
  have u := of_frameBody m.andE₂
  have v := of_frameBody a.andE₂
  exact .andI (mul_lt _ _ _ _ _ pos) (frameBody_of (intertwines_comp pos u.andE₁ v.andE₁)
    (frameTest_mul hp a.andE₁ u.andE₂ v.andE₂))

theorem coordinate_frame (hp : Γ ⊢[PRAAx] le two p) (m : Γ ⊢[PRAAx] member p t d k T B M)
    (v : Γ ⊢[PRAAx] member p t d k T B V) (e : Γ ⊢[PRAAx] test p t (d*k) M V ≐ zero) :
    Γ ⊢[PRAAx] member p (d*k) d k (copies p d k B) B (coordinates p t (d*k) M V) := by
  have pos := le_trans Common.one_le_two hp
  have u := of_frameBody m.andE₂
  have w := of_frameBody v.andE₂
  have f := factor hp v.andE₁ e
  exact .andI (mul_lt _ _ _ _ _ pos) (frameBody_of
    (factor_intertwines hp (frameInverse_spec u.andE₂).andE₂ u.andE₁ w.andE₁ f)
    (frameTest_factor pos w.andE₂ f))

#print axioms test_symm
#print axioms test_trans
#print axioms compose
#print axioms coordinate_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
