import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLocalOperator
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMovedFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxGramFrame

/-! # Trace support after two finite unitary translations

Input the cleared translation matrices and their factors L and H.
Their local unitary identities give the common denominator bound
on support for the translated signed points. The trace estimate
itself holds for arbitrary translation arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs diagonalArgs moved movedInverse moved_frames operator operatorArgs
    adjoint orderField targetField sourceField)
open ModularArithmetic.PrimePowerCRT (subst_primePart)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitaryParts (X Y : QBody) (T P U V L H z K : PTm n) :=
  frameParts X (adjoint X orderField targetField) Y (adjoint Y orderField sourceField)
    (ZT.ofNat L*ZT.ofNat L) (ZT.ofNat H*ZT.ofNat H) T P U V z K

theorem translated_parts (f g : PTm 2) (X Y : QBody) (T P U V a L H K x : PTm n)
    (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (hp : Γ ⊢[PRAAx] le one P) (h6 : Γ ⊢[PRAAx] P ≐ num 6*a)
    (ha : Γ ⊢[PRAAx] lt a (phi P))
    (h : Γ ⊢[PRAAx] unitaryParts X Y T P U V L H (frameArgs P U V (diagonalArgs T a K x)) K) :
    Γ ⊢[PRAAx] frameParts (moved f X targetField sourceField) (movedInverse f X targetField sourceField)
      (moved g Y sourceField targetField) (movedInverse g Y sourceField targetField)
      (ZT.ofNat L*ZT.ofNat L) (ZT.ofNat H*ZT.ofNat H) T P U V (frameArgs P U V (diagonalArgs T a K x)) K := by
  unfold frameParts
  ipra_enter [_hb,hr] with [h2,h3,hp,h6,ha] using [dvd,rem,subst_ap2,two,phi,
    diagonalArgs,frameArgs,subst_pairT,subst_primePart,liftZ,ZT.subst_mul,ZT.subst_ofNat]
  have w := Prf.impE h.allImpOpen.wk hr
  simp only [Syn.shift,diagonalArgs,frameArgs,subst_pairT,liftZ,ZT.subst_mul,ZT.subst_ofNat] at w
  exact moved_frames f g X Y _ _ _ _ _ _ _ _ _ _ h2 h3 hp h6 ha hr w

def translatedLaw (f g : PTm 2) (X Y W : QBody) (T P U V a L H d M x r y b : PTm n) (π : QT n) :=
  let C := L*H
  let K := P*(C*d*(M*M))
  let z := frameArgs P U V (diagonalArgs T a K x)
  let A := movedInverse f X targetField sourceField
  let B := moved g Y sourceField targetField
  linearEstimate (operator A B) W (U*V) (U*V*phi P) T P (C*d) M r (operatorArgs T P U V z) y b π ⋏
    (unitaryParts X Y T P U V L H z K ⟶ allBounds A B W T P U V C d C M z r y π)

theorem translated_law (f g : PTm 2) (X Y W : QBody) (T P U V a L H d M l x r y b : PTm n)
    (π : QT n) (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*a) (ha : Γ ⊢[PRAAx] lt a (phi P))
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] translatedLaw f g X Y W T P U V a L H d M x r y b π := by
  let K := P*(L*H*d*(M*M))
  let z := frameArgs P U V (diagonalArgs T a K x)
  have h := polynomial_law (moved f X targetField sourceField) (movedInverse f X targetField sourceField)
    (moved g Y sourceField targetField) (movedInverse g Y sourceField targetField) W
    (ZT.ofNat L*ZT.ofNat L) (ZT.ofNat H*ZT.ofNat H) T P U V (L*H) d (L*H) M l z r y b π
    (Common.one_le_mul L H hl hh) hd data
  have u := Prf.impE h.andE₂ (joint_scale L H)
  exact .andI h.andE₁ (.impI (.impE u.wk (translated_parts f g X Y T P U V a L H K x
    h2.wk h3.wk data.conductor.wk h6.wk ha.wk Prf.hyp0)))

def localTranslatedLaw (f g : PTm 2) (X Y W : QBody) (T P U V a L H d M x r y b : PTm n) (π : QT n) :=
  let C := L*H
  let K := P*(C*d*(M*M))
  let z := frameArgs P U V (diagonalArgs T a K x)
  let A := movedInverse f X targetField sourceField
  let B := moved g Y sourceField targetField
  localOperatorEstimate (operator A B) W (U*V) (U*V*phi P) T P (C*d) M r (operatorArgs T P U V z) y b π ⋏
    (unitaryParts X Y T P U V L H z K ⟶ localBounds A B W T P U V C d C M z r y π)

theorem local_translated_law (f g : PTm 2) (X Y W : QBody) (T P U V a L H d M l x r y b : PTm n)
    (π : QT n) (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*a) (ha : Γ ⊢[PRAAx] lt a (phi P))
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] localTranslatedLaw f g X Y W T P U V a L H d M x r y b π := by
  let K := P*(L*H*d*(M*M))
  let z := frameArgs P U V (diagonalArgs T a K x)
  have h := translated_law f g X Y W T P U V a L H d M l x r y b π h2 h3 h6 ha hl hh hd data
  have eq := local_bounds (movedInverse f X targetField sourceField) (moved g Y sourceField targetField)
    W T P U V (L*H) d (L*H) M l z r y π data.conductor data.annihilator
  exact .andI (local_operator_estimate _ _ _ _ _ _ _ _ l _ _ _ _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hl hh) hd) data)
    (.impI (eq.wk.iffMpr (.impE h.andE₂.wk Prf.hyp0)))

#print axioms local_translated_law
#print axioms translated_parts
#print axioms translated_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
