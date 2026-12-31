import IPRADerivations.Algebra.QuadraticImageRecovery
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxMovedFrame
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerFlat
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerImage

/-! # Bounding an input denominator by local inverse rows

Write H = C d. Each prime supplies its own row expressing C u as
a linear combination of the local entries, modulo the corresponding
prime power of P H D. On support this forces u to be a multiple
of d η. The quotient is computed from u, with no prime parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (scale principalBit principal_mod recovered recover_image)
open ModularArithmetic.PrimePowerCRT
  (patchMatrix patched flat patch_flat matchesImage match_image)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem flat_level (f g : ZB) (L T P H D l x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l))
    (h : Γ ⊢[PRAAx] entrySupport f g L T P (P*(H*D)) x η) :
    Γ ⊢[PRAAx] le one (principalBit (patched (flat f)) (patched (flat g))
      (-ZT.ofNat T) (ZT.ofNat one) η (H*D) (L*phi P) (pairT (P*(H*D)) (pairT (phi P) x))) := by
  let K := P*(H*D)
  have pos := Common.one_le_mul _ _ hh hd
  have hk := Common.one_le_mul _ _ hp pos
  have hv : Γ ⊢[PRAAx] dvd (H*D) K := dvd_of_multiple (mul_comm P (H*D))
  have t := (entry_support f g L T P D l K x η hp hk hn hc ht).iffMpr h
  have e := (mixed_slots _ _ _ _ _ _ _ η hp pos).iffMpr t
  have b := ((cleared_iff _ _ L T P H D l _ η hp hh hd hn hc ht).iffMp e).andE₂
  have m := fun u => ZB.sameMod_of_dvd hk pos hv (patch_flat u L (phi P) K x hk)
  exact (principal_mod _ _ _ _ _ _ η _ _ _ _ pos (m f) (m g)).iffMp b

/-- A row of the inverse transformation at every prime. Here v is
one rational input numerator and E clears the inverse matrices. -/
def inverseRow (A X B : QBody) (r s : ZB) (U V T P C d E D x y : PTm n) (v : QT n) :=
  let f := QBody.slots A X B
  let z := QBody.slotArgs T U V (phi P) x
  matchesImage (flat f.re) (flat f.im) r s (-ZT.ofNat T) (ZT.ofNat one)
    (scale (ZT.ofNat C) (scale (ZT.ofNat E) v))
    (P*(C*d*D)) (U*V*phi P) (pairT (phi P) z) y

theorem entry_denominator (f g r s : ZB) (L T P C d E D l x y : PTm n) (η v : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hf : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l))
    (h : Γ ⊢[PRAAx] entrySupport f g L T P (P*(C*d*D)) x η)
    (hr : Γ ⊢[PRAAx] matchesImage (flat f) (flat g) r s (-ZT.ofNat T) (ZT.ofNat one)
      (scale (ZT.ofNat C) (scale (ZT.ofNat E) v)) (P*(C*d*D)) (L*phi P) (pairT (phi P) x) y) :
    Γ ⊢[PRAAx] recovered (-ZT.ofNat T) (ZT.ofNat one) η (scale (ZT.ofNat E) v) d D := by
  have hh := Common.one_le_mul _ _ hf hd
  have hk := Common.one_le_mul _ _ hp (Common.one_le_mul _ _ hh hm)
  have hv := dvd_of_multiple (Γ := Γ) (mul_comm P (C*d*D))
  have t := flat_level f g L T P (C*d) D l x η hp hh hm hn hc ht h
  have a := match_image (flat f) (flat g) r s (-ZT.ofNat T) (ZT.ofNat one)
    (scale (ZT.ofNat C) (scale (ZT.ofNat E) v)) _ (L*phi P) (pairT (phi P) x) y hk hr
  exact recover_image _ _ (patched r) (patched s) _ _ η _ C d D _ _ _ (pairT (P*(C*d*D)) y)
    hf hd hm hk hv hn t a.andE₁ a.andE₂

theorem moved_denominator (A X B : QBody) (r s : ZB) (U V T P C d E D l x y : PTm n) (η v : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hf : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l))
    (h : Γ ⊢[PRAAx] movedSupport A X B U V T P (P*(C*d*D)) x η)
    (hr : Γ ⊢[PRAAx] inverseRow A X B r s U V T P C d E D x y v) :
    Γ ⊢[PRAAx] recovered (-ZT.ofNat T) (ZT.ofNat one) η (scale (ZT.ofNat E) v) d D := by
  exact entry_denominator _ _ r s (U*V) T P C d E D l (QBody.slotArgs T U V (phi P) x) y
    η v hp hf hd hm hn hc ht h hr

#print axioms entry_denominator
#print axioms flat_level
#print axioms moved_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
