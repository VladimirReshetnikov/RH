import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportLevel

/-! # Restricting level lifts to the common block of a cut

Apply the same integral selector to both lift matrices. The selector
includes the first coordinates and pads the other two blocks with zeros. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_hcat_vcat matMul_zero_right
  matAdd_congr_matEq matAdd_zero_right)
open RationalIntegralBlocks (integerRect integer_identity integer_zero integer_vcat)
open RationalLevelColumns (level transport_of_level)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D Y Z a b m k r M : PTm n}

def commonSelector (p q r : PTm n) :=
  vcatMat (vcatMat (identityMat p) (zeroMat q p) p q p) (zeroMat r p) (p+q) r p

ipra_subst commonSelector [subst_vcatMat,subst_identityMat,subst_zeroMat]

theorem integral_selector (p q r : PTm n) :
    Γ ⊢[PRAAx] integerRect (commonSelector p q r) (p+q+r) p :=
  integer_vcat (integer_vcat (integer_identity p) (integer_zero q p)) (integer_zero r p)

theorem select_common (x : Cut n) (b r : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (x.basis b r) (commonSelector x.p x.q r) b (x.width+r) x.p)
      x.common b x.p := by
  refine matEq_trans (matMul_hcat_vcat (x.head b) x.last _ _ b x.width r x.p) ?_
  refine matEq_trans (matAdd_congr_matEq ?_ (matMul_zero_right b r x.p x.last))
    (matAdd_zero_right x.common b x.p)
  exact matEq_trans (matMul_hcat_vcat x.common x.extra _ _ b x.p x.q x.p)
    (matEq_trans (matAdd_congr_matEq (matMul_id_right x.common b x.p)
      (matMul_zero_right b x.q x.p x.extra)) (matAdd_zero_right x.common b x.p))

def commonPart (x : Cut n) (Y m r : PTm n) :=
  matMul Y (commonSelector x.p x.q r) m (x.width+r) x.p

theorem common_level (x : Cut n)
    (h : Γ ⊢[PRAAx] level A B C D (x.basis b r) Y Z a b m k (x.width+r) M) :
    Γ ⊢[PRAAx] level A B C D x.common (x.commonPart Y m r) (x.commonPart Z k r) a b m k x.p M :=
  transport_of_level h (integral_selector x.p x.q r) (x.select_common b r)

#print axioms common_level

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
