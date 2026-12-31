import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDiagonalMod
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMovedFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetWord

/-! # The moved frame and its inverse respect local residues

The forward product uses the diagonal norm witnesses. The reverse
product uses the adjoints of both factors and the column signs.
Neither step divides by a clearing factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (rectMod signature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moved_rect_mod (f size other : PTm 2) (A B : QBody)
    (T P U V a K x y p N M k : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one k)
    (hn : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V (diagonalArgs T a K x)) ≐ N)
    (hm : Γ ⊢[PRAAx] inst2 other zero (frameArgs P U V (diagonalArgs T a K x)) ≐ M)
    (hn' : Γ ⊢[PRAAx] inst2 size zero (frameArgs P U V (diagonalArgs T a K y)) ≐ N)
    (hm' : Γ ⊢[PRAAx] inst2 other zero (frameArgs P U V (diagonalArgs T a K y)) ≐ M)
    (hf : Γ ⊢[PRAAx] sameMask f N (frameArgs P U V (diagonalArgs T a K x))
      (frameArgs P U V (diagonalArgs T a K y)))
    (e : Γ ⊢[PRAAx] rectMod (target A) (target B) k (N*phi P) (N*phi P)
      (pairT p (frameArgs P N M (frameArgs P U V (diagonalArgs T a K x))))
      (pairT p (frameArgs P N M (frameArgs P U V (diagonalArgs T a K y))))) :
    let z := fun t => pairT p (frameArgs P N M (frameArgs P U V (diagonalArgs T a K t)))
    let compares := fun C D => rectMod (target C) (target D) k (N*phi P) (N*phi P) (z x) (z y)
    Γ ⊢[PRAAx] compares (moved f A size other) (moved f B size other) ⋏
      compares (movedInverse f A size other) (movedInverse f B size other) := by
  let z := frameArgs P U V (diagonalArgs T a K x)
  let w := frameArgs P U V (diagonalArgs T a K y)
  let D := diagonalFrame f size
  have ht := diagonal_parameter (Γ := Γ) T P U V a K x zero
  have ht' := diagonal_parameter (Γ := Γ) T P U V a K y zero
  have ho := order_field (Γ := Γ) P U V (diagonalArgs T a K x)
  have ho' := order_field (Γ := Γ) P U V (diagonalArgs T a K y)
  have read (X Y : QBody) := target_rect_iff X Y P N M z w p p k hP hk
  have adj (X Y : QBody) := adjoint_rect_mod X Y orderField size P N z w p p k hk ho hn ho' hn'
  have prod (R S X Y : QBody) :=
    target_product_mod R S X Y diagonalParameter orderField size other T P N M z w p p k
      hP hk ht ho hn hm ht' ho' hn' hm'
  have d := diagonal_frame_mod f size T P U V a K x y p N k hk hn hn' hf
  have b := signed_rect_mod f size _ _ N (phi P) z w p p k hk hn hn' hf (adj D D d)
  exact .andI (prod D D A B ((read D D).iffMp d) e)
    (prod (adjoint A orderField size) (adjoint B orderField size)
      (reverseFrame (signature f) D size) (reverseFrame (signature f) D size)
      ((read _ _).iffMp (adj A B ((read A B).iffMpr e))) ((read _ _).iffMp b))

#print axioms moved_rect_mod

end LeanProofs.IPRA.Analysis.CyclotomicFrame
