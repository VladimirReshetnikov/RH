import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportLevel

/-! # Integral level lifts of the last columns of a cut -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat hcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_hcat_vcat matMul_zero_right
  matAdd_congr_matEq matAdd_zero_left)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_identity integer_zero integer_vcat)
open RationalLevelColumns (level transport_of_level)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D Y Z a b m k r M : PTm n}

def tailSelector (w r : PTm n) := vcatMat (zeroMat w r) (identityMat r) w r r

ipra_subst tailSelector [subst_vcatMat,subst_zeroMat,subst_identityMat]

def tailPart (x : Cut n) (Y m r : PTm n) :=
  matMul Y (tailSelector x.width r) m (x.width+r) r

def tailLift (x : Cut n) (Y Z m k r M : PTm n) :=
  vcatMat (scaleMat (natCode M) (x.tailPart Y m r) m r) (x.tailPart Z k r) m k r

theorem select_tail (x : Cut n) (b r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (x.basis b r) (tailSelector x.width r) b (x.width+r) r)
      x.last b r :=
  matEq_trans (matMul_hcat_vcat (x.head b) x.last _ _ b x.width r r)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right b x.width r _) (matMul_id_right x.last b r))
      (matAdd_zero_left x.last b r))

theorem tail_level (x : Cut n)
    (h : Γ ⊢[PRAAx] level A B C D (x.basis b r) Y Z a b m k (x.width+r) M) :
    Γ ⊢[PRAAx] level A B C D x.last (x.tailPart Y m r) (x.tailPart Z k r) a b m k r M :=
  transport_of_level h (integer_vcat (integer_zero x.width r) (integer_identity r)) (x.select_tail b r)

theorem tail_lift (x : Cut n)
    (h : Γ ⊢[PRAAx] level A B C D (x.basis b r) Y Z a b m k (x.width+r) M) :
    let W := x.tailLift Y Z m k r M
    Γ ⊢[PRAAx] integerRect W (m+k) r ⋏
      matEq (matMul (hcatMat A B a m k) W a (m+k) r) (zeroMat a r) a r ⋏
      matEq (matMul (hcatMat C D b m k) W b (m+k) r) x.last b r := by
  have lv := x.tail_level h
  exact .andI (integer_vcat (integer_scale M lv.andE₁) lv.andE₂.andE₁) lv.andE₂.andE₂

#print axioms tail_level
#print axioms tail_lift

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
