import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFramePullback
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedPoints

/-! # A common modular operator for translated trace digits

The local diagonal norm construction and the two unitary tests
supply the inverse of each frame operator up to the square of
the clearing factor. Only the adjoint tests are needed in addition. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs diagonalArgs moved movedInverse operator operatorArgs targetField sourceField)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translatedOperator (f g : PTm 2) (X Y : QBody) :=
  QBody.patch (operator (movedInverse f X targetField sourceField) (moved g Y sourceField targetField))

def digitModulus (P C m : PTm n) := (C*P)*(C*P)*m

def translatedFrame (T P U V a K x : PTm n) :=
  frameArgs P U V (diagonalArgs T a K x)

def translatedArgs (T P U V a K x : PTm n) :=
  pairT K (operatorArgs T P U V (translatedFrame T P U V a K x))

def translatedUnitary (X Y : QBody) (T P U V a L H K x : PTm n) :=
  unitaryParts X Y T P U V L H (translatedFrame T P U V a K x) K

def translatedAdjoints (f g : PTm 2) (X Y G : QBody) (w : ZB) (T P U V a K x r z : PTm n) :=
  signedAdjoints (moved f X targetField sourceField) (movedInverse f X targetField sourceField)
    (moved g Y sourceField targetField) (movedInverse g Y sourceField targetField)
    G w T P U V (translatedFrame T P U V a K x) K r z

theorem translated_gram (f g : PTm 2) (X Y G : QBody) (w : ZB) (T P U V a L H x r z m : PTm n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (hp : Γ ⊢[PRAAx] le one P) (h6 : Γ ⊢[PRAAx] P ≐ num 6*a)
    (ha : Γ ⊢[PRAAx] lt a (phi P)) (hl : Γ ⊢[PRAAx] le one L)
    (hh : Γ ⊢[PRAAx] le one H) (hm : Γ ⊢[PRAAx] le one m)
    (u : Γ ⊢[PRAAx] translatedUnitary X Y T P U V a L H (digitModulus P (L*H) m) x)
    (adj : Γ ⊢[PRAAx] translatedAdjoints f g X Y G w T P U V a (digitModulus P (L*H) m) x r z) :
    Γ ⊢[PRAAx] signedGram (translatedOperator f g X Y) G w (U*V*phi P) (U*V) (phi P) P T (L*H)
      (translatedArgs T P U V a (digitModulus P (L*H) m) x) r z m := by
  have t := translated_parts f g X Y T P U V a L H (digitModulus P (L*H) m) x h2 h3 hp h6 ha u
  refine frame_signed_gram _ _ _ _ G w _ _ T P U V _ (L*H) r z m hp
    (Common.one_le_mul _ _ hl hh) hm ?_ t adj
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms translated_gram

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
