import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDiagonalFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxGramFrame

/-! # Trace and denominator bounds for integral diagonal frames

The masks specify the two signatures. Evaluate both diagonal
matrices at the modulus used for the trace test. The local
Gram identities then hold for every required prime component,
without any extra denominator from either frame. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs diagonalArgs diagonalFrame diagonal_gram operator operatorArgs
    targetField sourceField reverseFrame)
open LeanProofs.IPRA.QBody (signature signature_signs)
open ModularArithmetic.PrimePowerCRT (subst_primePart)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagonal_parts (f g : PTm 2) (T P U V a K x : PTm n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (hp : Γ ⊢[PRAAx] le one P) (h6 : Γ ⊢[PRAAx] P ≐ num 6*a)
    (ha : Γ ⊢[PRAAx] lt a (phi P)) :
    Γ ⊢[PRAAx] gramParts (signature f) (signature g) (diagonalFrame f targetField)
      (diagonalFrame g sourceField) T P U V one one (diagonalArgs T a K x) K := by
  unfold gramParts
  ipra_enter [_hb,hr] with [h2,h3,hp,h6,ha] using [dvd,rem,subst_ap2,two,phi,
    diagonalArgs,subst_pairT,subst_primePart]
  exact diagonal_gram f g _ _ _ _ _ _ _ _ h2 h3 hp h6 ha hr

def diagonalFrameLaw (f g : PTm 2) (W : QBody) (T P U V a d M x r y b : PTm n) (π : QT n) :=
  let K := P*(one*d*(M*M))
  let z := frameArgs P U V (diagonalArgs T a K x)
  let A := reverseFrame (signature f) (diagonalFrame f targetField) targetField
  let B := diagonalFrame g sourceField
  linearEstimate (operator A B) W (U*V) (U*V*phi P) T P (one*d) M r (operatorArgs T P U V z) y b π ⋏
    allBounds A B W T P U V one d one M z r y π

theorem diagonal_frame_law (f g : PTm 2) (W : QBody) (T P U V a d M l x r y b : PTm n) (π : QT n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*a) (ha : Γ ⊢[PRAAx] lt a (phi P))
    (hd : Γ ⊢[PRAAx] le one d) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] diagonalFrameLaw f g W T P U V a d M x r y b π := by
  let K := P*(one*d*(M*M))
  let u := diagonalArgs T a K x
  let X := diagonalFrame f targetField
  let Y := diagonalFrame g sourceField
  have h := gram_parts (signature f) (signature g) X Y T P U V one one u K
    (signature_signs f _ _) (signature_signs g _ _)
    (diagonal_parts f g T P U V a K x h2 h3 data.conductor h6 ha)
  refine .andI (linear_estimate _ W _ _ _ _ _ _ l r _ y b π
    (Common.one_le_mul _ _ (le_refl _) hd) data)
    (polynomial_bounds X _ Y _ W _ _ _ _ _ _ one d one M l _ r y π (le_refl _) hd data ?_ h)
  apply ZT.derive
  simp [ZT.toZ_mul,ZT.toZ_ofNat]

#print axioms diagonal_parts
#print axioms diagonal_frame_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
