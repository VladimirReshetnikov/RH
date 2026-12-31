import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicComposedFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDiagonalFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseScale

/-! # Right translations of integral diagonal frames

For a point X and a cleared translation M, store X M and
M* X* diag(s). Each inverse test for the moved point reduces
to the local unitary test M M* for the translation alone.
The scale is unchanged, including at primes dividing it. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.QBody (signature signature_signs unit_scale)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def moved (f : PTm 2) (M : QBody) (size other : PTm 2) :=
  frameProduct (diagonalFrame f size) M diagonalParameter orderField size other

def movedInverse (f : PTm 2) (M : QBody) (size other : PTm 2) :=
  let A := reverseFrame (signature f) (diagonalFrame f size) size
  frameProduct (adjoint M orderField size) A diagonalParameter orderField size other

theorem move_inverse (f size other : PTm 2) (M : QBody) (T P U V x K p : PTm n) (e : ZT n)
    (ht : Γ ⊢[PRAAx] inst2 diagonalParameter zero x ≐ T)
    (ho : Γ ⊢[PRAAx] inst2 orderField zero x ≐ P)
    (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U) (hv : Γ ⊢[PRAAx] inst2 other zero x ≐ V)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hd : Γ ⊢[PRAAx] inverseColumns (diagonalFrame f size)
      (reverseFrame (signature f) (diagonalFrame f size) size) (-ZT.ofNat T) (ZT.ofNat one)
      (ZT.ofNat one*ZT.ofNat one) P U V x K p)
    (hm : Γ ⊢[PRAAx] inverseColumns M (adjoint M orderField size) (-ZT.ofNat T) (ZT.ofNat one)
      e P U V x K p) :
    Γ ⊢[PRAAx] inverseColumns (moved f M size other) (movedInverse f M size other)
      (-ZT.ofNat T) (ZT.ofNat one) e P U V x K p :=
  inverse_scale _ _ _ _ _ _ _ _ _ _ _ _ hk (unit_scale e)
    (composed_inverse _ M _ _ diagonalParameter orderField size other T P U V x K p _ e
      ht ho hu hv hp hk hd hm)

theorem moved_frames (f g : PTm 2) (M N : QBody) (e h : ZT n) (T P U V a K x p : PTm n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (hP : Γ ⊢[PRAAx] le one P) (h6 : Γ ⊢[PRAAx] P ≐ num 6*a)
    (ha : Γ ⊢[PRAAx] lt a (phi P)) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] frameTests M (adjoint M orderField targetField)
      N (adjoint N orderField sourceField) e h T P U V (frameArgs P U V (diagonalArgs T a K x))
        (primePart p K) p) :
    Γ ⊢[PRAAx] frameTests (moved f M targetField sourceField) (movedInverse f M targetField sourceField)
      (moved g N sourceField targetField) (movedInverse g N sourceField targetField)
      e h T P U V (frameArgs P U V (diagonalArgs T a K x)) (primePart p K) p := by
  let y := diagonalArgs T a K x
  have hk := part_positive p K hp
  have hd := gram_frames _ _ _ _ T P U V one one y _ p hk
    (signature_signs f _ _) (signature_signs g _ _) (diagonal_gram f g T P U V a K x p h2 h3 hP h6 ha hp)
  have ht := diagonal_parameter (Γ := Γ) T P U V a K x zero
  have ho := order_field (Γ := Γ) P U V y
  have hu := target_field (Γ := Γ) P U V y
  have hv := source_field (Γ := Γ) P U V y
  exact .andI
    (move_inverse f targetField sourceField M _ _ _ _ _ _ _ _ ht ho hu hv hP hk hd.andE₁ hm.andE₁)
    (move_inverse g sourceField targetField N _ _ _ _ _ _ _ _ ht ho hv hu hP hk hd.andE₂ hm.andE₂)

#print axioms move_inverse
#print axioms moved_frames

end LeanProofs.IPRA.Analysis.CyclotomicFrame
