import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameRestriction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxSignedAdjoint

/-! # One local precision for support and the binary trace digit

Compute the frames once, at K = (CP)² · 2dM². Restrict their
inverse identities to P(CdM²) and the Gram identity to 2(CP)².
The prime-dependent entries and the CRT operator both retain K as
their input, including at primes dividing the clearing factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (moved movedInverse operator operatorArgs targetField sourceField)
open LeanProofs.IPRA.QBody (slotSigns)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def workingBase (d M : PTm n) := two*(d*(M*M))

def workingModulus (P C d M : PTm n) := digitModulus P C (workingBase d M)

theorem working_base_positive (d M : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le one (workingBase d M) :=
  Common.one_le_mul _ _ Common.one_le_two
    (Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hm hm))

theorem support_dvd_working (P C d M : PTm n) :
    Γ ⊢[PRAAx] dvd (P*(C*d*(M*M))) (workingModulus P C d M) := by
  refine dvd_of_multiple (k := C*P*two) ?_
  unfold workingModulus workingBase digitModulus
  ipra_ring

def commonSupport (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x r y b : PTm n) (π : QT n) :=
  let z := translatedFrame T P U V a (workingModulus P C d M) x
  let A := movedInverse f X targetField sourceField
  let B := moved g Y sourceField targetField
  localOperatorEstimate (operator A B) W (U*V) (U*V*phi P) T P (C*d) M r (operatorArgs T P U V z) y b π ⋏
    localBounds A B W T P U V C d C M z r y π

def commonGram (f g : PTm 2) (X Y : QBody) (T P U V a C d M x : PTm n) :=
  let K := workingModulus P C d M
  signedGram (translatedOperator f g X Y) positiveBlocks (slotSigns f g)
    (U*V*phi P) (U*V) (phi P) P T C (translatedArgs T P U V a K x) (positiveArgs P)
    (pairT V (translatedFrame T P U V a K x)) two

theorem common_level (f g : PTm 2) (X Y W : QBody) (T P U V a L H d M l x r y b : PTm n)
    (π : QT n) (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*a) (ha : Γ ⊢[PRAAx] lt a (phi P))
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π)
    (u : Γ ⊢[PRAAx] translatedUnitary X Y T P U V a L H (workingModulus P (L*H) d M) x) :
    Γ ⊢[PRAAx] commonSupport f g X Y W T P U V a (L*H) d M x r y b π ⋏
      commonGram f g X Y T P U V a (L*H) d M x := by
  let C := L*H
  let K := workingModulus P C d M
  let z := translatedFrame T P U V a K x
  have hp := data.conductor
  have hc := Common.one_le_mul _ _ hl hh
  have hm := working_base_positive d M hd data.positive
  have hk := digit_modulus_positive P C _ hp hc hm
  have t := translated_parts f g X Y T P U V a L H K x h2 h3 hp h6 ha u
  have small := frame_parts_restrict _ _ _ _ _ _ T P U V z K _ hk (support_dvd_working P C d M) t
  have e := polynomial_bounds _ _ _ _ W _ _ T P U V C d C M l z r y π
    hc hd data (joint_scale L H) small
  have eq := local_bounds (movedInverse f X targetField sourceField) (moved g Y sourceField targetField)
    W T P U V C d C M l z r y π hp data.annihilator
  have gram := translated_gram f g X Y positiveBlocks (slotSigns f g) T P U V a L H x
    (positiveArgs P) (pairT V z) (workingBase d M) h2 h3 hp h6 ha hl hh hm u
    (translated_adjoints f g X Y T P U V a K x hp)
  exact .andI (.andI (local_operator_estimate _ _ _ _ _ _ _ _ l _ _ _ _ _
    (Common.one_le_mul _ _ hc hd) data) (eq.iffMpr e))
    (signed_gram_restrict _ _ _ _ _ _ _ _ _ _ _ _ _ two hk
      (dvd_of_multiple (k := d*(M*M)) (.eqRefl _)) gram)

#print axioms working_base_positive
#print axioms support_dvd_working
#print axioms common_level

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
