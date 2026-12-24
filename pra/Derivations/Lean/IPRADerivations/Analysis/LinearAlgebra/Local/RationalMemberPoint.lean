import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitMember
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCenterDilation

/-! # Decoding words of the lattice membership grid

For index c the side is c(2H+1), while the center has entries cH.
Copying an ordinary word of radius cH into this radix preserves its
column. All words in the larger grid still decode injectively. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnSearch (radix subst_radix centerColumn subst_centerColumn gridPoint
  subst_gridPoint gridPoint_integer read widen widen_value center_dilation radix_dilation)
open RationalDigitColumns (integer translate_injective)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c H j k : PTm n}

def memberPoint (d c H k : PTm n) :=
  gridPoint (scaleMat (natCode c) (centerColumn d H) d one) d (radix H*c) k

ipra_subst memberPoint [subst_gridPoint,subst_scaleMat,subst_natCode,subst_centerColumn,subst_radix]

theorem memberPoint_integer (d c H k : PTm n) :
    Γ ⊢[PRAAx] integerRect (memberPoint d c H k) d one :=
  gridPoint_integer _ _ (integer_scale c (integer _ _ _))

theorem memberPoint_widen (d H j : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] matEq (memberPoint d c H (widen d (c*H) (radix H*c) j))
      (read d (c*H) j) d one :=
  widen_value j (radix_dilation H hc) (center_dilation d H c)

theorem memberPoint_injective (hc : Γ ⊢[PRAAx] le one c)
    (hj : Γ ⊢[PRAAx] lt j (pw (radix H*c) d)) (hk : Γ ⊢[PRAAx] lt k (pw (radix H*c) d))
    (eq : Γ ⊢[PRAAx] matEq (memberPoint d c H j) (memberPoint d c H k) d one) :
    Γ ⊢[PRAAx] j ≐ k :=
  translate_injective _ (Common.one_le_mul _ _ (Common.one_le_succ (two*H)) hc) hj hk eq

#print axioms subst_memberPoint
#print axioms memberPoint_integer
#print axioms memberPoint_widen
#print axioms memberPoint_injective

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
