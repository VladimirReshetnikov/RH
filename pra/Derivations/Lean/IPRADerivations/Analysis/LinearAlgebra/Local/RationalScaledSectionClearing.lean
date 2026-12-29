import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMovedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledSectionRank
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # Clearing a rational inverse from a scaled section

If U V agrees with p^r I through r+1 digits and V is p-integral,
correcting U (p^(-r) V) uses a p-integral matrix. The exact inverse
of U becomes p-integral after scaling by p^r. A larger exponent
can be shared between different bases. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalFullRankSolver (leftInverse)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matInv_unique)
open RationalMatrixScaling (scaleMat subst_scaleMat scalarMat scaleMat_mul_left scaleMat_mul_right
  wellFormedRect_scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s r a X U V m d h : PTm n}

namespace RationalEntryExpansion

open RationalMatrixValuation (bound_mono integral_of_scaled_bound bound_of_scaled_integral pPow_code)

theorem cleared_mono (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le r a)
    (hv : Γ ⊢[PRAAx] cleared p r V m d) : Γ ⊢[PRAAx] cleared p a V m d := by
  unfold cleared at hv ⊢
  ipra_rw [← pPow_code p r] at hv using [subst_integralRect,subst_scaleMat]
  ipra_rw [← pPow_code p a] using [subst_integralRect,subst_scaleMat]
  exact integral_of_scaled_bound (s := ⟨zero,a⟩) hp (bound_mono
    (le_congr (zero_add _).eqSymm (zero_add _).eqSymm ha)
    (bound_of_scaled_integral (s := ⟨zero,r⟩) hp hv))

theorem cleared_mul_left (hp : Γ ⊢[PRAAx] prime p)
    (ix : Γ ⊢[PRAAx] integralRect p X h m) (hv : Γ ⊢[PRAAx] cleared p a V m d) :
    Γ ⊢[PRAAx] cleared p a (matMul X V h m d) h d :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)) (integralRect_matMul _ _ _ _ _ _ hp ix hv)

theorem cleared_mul_right (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] cleared p a V m d) (ix : Γ ⊢[PRAAx] integralRect p X d h) :
    Γ ⊢[PRAAx] cleared p a (matMul V X m d h) m h :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)) (integralRect_matMul _ _ _ _ _ _ hp hv ix)

#print axioms cleared_mono
#print axioms cleared_mul_left
#print axioms cleared_mul_right

end RationalEntryExpansion

namespace RationalMatrixValuation

open RationalEntryExpansion (cleared cleared_eq cleared_mono cleared_mul_left cleared_mul_right)

theorem scaled_section_cleared (hp : Γ ⊢[PRAAx] prime p) (prec : Γ ⊢[PRAAx] le (r+one) s)
    (ha : Γ ⊢[PRAAx] le r a) (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (sec : Γ ⊢[PRAAx] modAt p s (matMul U V m m m) (scalarMat (natCode (pw p r)) m) m m) :
    Γ ⊢[PRAAx] cleared p a (leftInverse U m m) m m := by
  have near := congrAt hp (rescale_near_identity hp prec sec)
    (scaleMat_mul_left _ _ _ _ _ _) (matEq_refl _ _ _)
  have eq := matInv_unique U _ _ m (scaled_section_rank hp prec sec).andE₂.andE₁
    (scaled_section_inverse hp prec sec)
  have hv : Γ ⊢[PRAAx] cleared p r (scaleMat (pInvPow p r) V m m) m m :=
    integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (clear_power_inverse r V m m hp) iv
  exact cleared_mono hp ha (cleared_eq hp eq (cleared_mul_right hp hv (near_inverse hp near).andE₁))

theorem scaled_section_product_cleared (hp : Γ ⊢[PRAAx] prime p) (prec : Γ ⊢[PRAAx] le (r+one) s)
    (ha : Γ ⊢[PRAAx] le r a) (ix : Γ ⊢[PRAAx] integralRect p X h m)
    (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (sec : Γ ⊢[PRAAx] modAt p s (matMul U V m m m) (scalarMat (natCode (pw p r)) m) m m) :
    Γ ⊢[PRAAx] cleared p a (matMul X (leftInverse U m m) h m m) h m :=
  cleared_mul_left hp ix (scaled_section_cleared hp prec ha iv sec)

#print axioms scaled_section_cleared
#print axioms scaled_section_product_cleared

end RationalMatrixValuation

end LeanProofs.IPRA.Analysis
