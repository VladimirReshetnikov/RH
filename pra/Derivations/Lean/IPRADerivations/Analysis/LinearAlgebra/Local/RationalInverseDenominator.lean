import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFamilyDenominator

/-! # Denominators for a matrix family and an inverse family

The two factors use separate row parameters, so they can clear a
transition from one local representative to another. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixDenominator

open_ipra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def invFamily (L : PTm 2) : PTm 2 :=
  ratInv (inst2 L (var 0) (sndT (var 1))) (fstT (var 1))

theorem inv_family_at (L : PTm 2) (p m u : PTm n) :
    Γ ⊢[PRAAx] inst2 (invFamily L) p (pairT m u) ≐ ratInv (inst2 L p u) m := by
  ipra_eval! [invFamily,subst_ratInv,subst_inst2]

def pointDen (L : PTm 2) (m D t u : PTm n) :=
  family L m D t * family (invFamily L) m D (pairT m u)

ipra_subst pointDen [subst_family,subst_pairT]

theorem point_den_positive (L : PTm 2) (m D t u : PTm n) :
    Γ ⊢[PRAAx] le one (pointDen L m D t u) :=
  Common.one_le_mul _ _ (family_positive L m D t) (family_positive (invFamily L) m D (pairT m u))

theorem point_den_dvd (L : PTm 2) (m D t u p : PTm n) (hp : Γ ⊢[PRAAx] le p D) :
    Γ ⊢[PRAAx] dvd (clear (inst2 L p t) m m) (family L m D t) ⋏
      dvd (clear (ratInv (inst2 L p u) m) m m) (family (invFamily L) m D (pairT m u)) := by
  have d := family_dvd (invFamily L) m D (pairT m u) p hp
  ipra_rw [inv_family_at] at d using [dvd,subst_clear]
  exact .andI (family_dvd L m D t p hp) d

#print axioms inv_family_at
#print axioms subst_pointDen
#print axioms point_den_positive
#print axioms point_den_dvd

end LeanProofs.IPRA.Analysis.RationalMatrixDenominator
