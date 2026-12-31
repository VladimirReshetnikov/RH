import IPRADerivations.Algebra.QuadraticPrincipalImage
import IPRADerivations.Algebra.QuadraticPrincipalMultiple
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.SignedModulusRestriction

/-! # Recovering a quadratic coefficient with a cleared denominator

Suppose the entries of a column lie in C d times the principal
ideal (η). If an integral linear combination represents C u modulo
a multiple of C d norm(η), then u itself lies in d (η). The
cancellation does not require any coprimality. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal

open_ipra
open HermitianForms (norm)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recovered (a b : ZT n) (η u : QT n) (d D : PTm n) :=
  let w := quotient a b η u (d*D)
  integral u d ⋏ QT.eqFm u (scale (ZT.ofNat d) (QT.mul a b η w))

theorem recover_multiple (a b : ZT n) (η u : QT n) (C d D : PTm n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] test a b η (scale (ZT.ofNat C) u) (C*d*D)) :
    Γ ⊢[PRAAx] recovered a b η u d D := by
  have k := Common.one_le_mul _ _ hd hm
  have hit : Γ ⊢[PRAAx] test a b η u (d*D) := by
    refine cancel_principal a b η u C (d*D) hc k ?_
    dsimp only [test]
    ipra_rw [← mul_assoc C d D] using [subst_remainder]
    exact h
  have e := fraction_quotient a b η u D d hm hd hn hit
  exact .andI (integral_of_scale _ _ _ hd e) e

theorem recover_image (f g r s : ZB) (a b : ZT n) (η u : QT n) (C d D K N x y : PTm n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one D)
    (hk : Γ ⊢[PRAAx] le one K) (hv : Γ ⊢[PRAAx] dvd (C*d*D) K)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm a b η) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] le one (principalBit f g a b η (C*d*D) N x))
    (hr : Γ ⊢[PRAAx] remainder (scale (ZT.ofNat C) u).re K ≐ remainder (image f g r s a b N x y).re K)
    (hi : Γ ⊢[PRAAx] remainder (scale (ZT.ofNat C) u).im K ≐ remainder (image f g r s a b N x y).im K) :
    Γ ⊢[PRAAx] recovered a b η u d D := by
  have pos := Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hd) hm
  refine recover_multiple _ _ _ _ C d D hc hd hm hn ?_
  exact (test_mod a b η _ (image f g r s a b N x y) _ pos
    (ZB.residue_of_dvd hk pos hv hr) (ZB.residue_of_dvd hk pos hv hi)).iffMpr
      (image_test f g r s a b η _ N _ _ pos h)

#print axioms recover_multiple
#print axioms recover_image

end LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
