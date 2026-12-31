import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCommonLevel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticPatchedProduct

/-! # The translated column used by the support and character calculations

The character calculation multiplies by the CRT matrix and then
pairs columns. The support calculation multiplies locally and then
uses CRT on each block. The resulting entries agree modulo the
support modulus, with the diagonal evaluated at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (moved movedInverse operator operatorArgs targetField sourceField)
open LeanProofs.IPRA.QBody
  (mulArgs blockArgs patch blocks congr_of_eq congr_trans mul_at patch_blocks_restrict)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonProduct (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x y i j k : PTm n) :=
  let K := workingModulus P C d M
  let S := P*(C*d*(M*M))
  let N := U*V*phi P
  let A := movedInverse f X targetField sourceField
  let B := moved g Y sourceField targetField
  let z := operatorArgs T P U V (translatedFrame T P U V a K x)
  let u := translatedArgs T P U V a K x
  QBody.congr (((translatedOperator f g X Y).mul W).cell (i*phi P+k) j
    (mulArgs (-ZT.ofNat T) (ZT.ofNat one) N u y))
    ((patch (blocks (operator A B) W)).cell i k
      (pairT S (blockArgs (-ZT.ofNat T) (ZT.ofNat one) (phi P) N j z y))) S

theorem common_product (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x y i j k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] commonProduct f g X Y W T P U V a C d M x y i j k := by
  have hk := digit_modulus_positive _ _ _ hp hc (working_base_positive d M hd hm)
  have hs := Common.one_le_mul _ _ hp
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hd) (Common.one_le_mul _ _ hm hm))
  exact congr_trans (congr_of_eq hs (mul_at (translatedOperator f g X Y) W _ _ _ _ _ _ _))
    (patch_blocks_restrict _ W _ _ _ (phi P) _ _ _ _ i j k hk (support_dvd_working P C d M))

/-- Simultaneous coefficient comparison for a whole input column. -/
def commonColumn (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x y j : PTm n) :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  Fm.all (Fm.all (commonProduct f g X Y W (up T) (up P) (up U) (up V) (up a) (up C)
    (up d) (up M) (up x) (up y) (var 1) (up j) (var 0)))

theorem common_column (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x y j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] commonColumn f g X Y W T P U V a C d M x y j :=
  .allI (.allI (common_product f g X Y W _ _ _ _ _ _ _ _ _ _ _ _ _
    (Order.shift_one_le (Order.shift_one_le hp)) (Order.shift_one_le (Order.shift_one_le hc))
    (Order.shift_one_le (Order.shift_one_le hd)) (Order.shift_one_le (Order.shift_one_le hm))))

def commonInput (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x r y b : PTm n) (π : QT n) :=
  commonSupport f g X Y W T P U V a C d M x r y b π ⋏
    commonColumn f g X Y W T P U V a C d M x y r

theorem common_input (f g : PTm 2) (X Y W : QBody) (T P U V a L H d M l x r y b : PTm n)
    (π : QT n) (h2 : Γ ⊢[PRAAx] dvd two T) (h3 : Γ ⊢[PRAAx] dvd (two+one) T)
    (h6 : Γ ⊢[PRAAx] P ≐ num 6*a) (ha : Γ ⊢[PRAAx] lt a (phi P))
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π)
    (u : Γ ⊢[PRAAx] unitaryFactors X Y T P U V a L H (workingModulus P (L*H) d M) x) :
    Γ ⊢[PRAAx] commonInput f g X Y W T P U V a (L*H) d M x r y b π ⋏
      commonGram f g X Y T P U V a (L*H) d M x := by
  have hc := Common.one_le_mul L H hl hh
  have hk := digit_modulus_positive P _ _ data.conductor hc (working_base_positive d M hd data.positive)
  have hu := unitary_of_factors X Y T P U V a L H _ x hk u
  have h := common_level f g X Y W T P U V a L H d M l x r y b π h2 h3 h6 ha hl hh hd data hu
  have c := common_column f g X Y W T P U V a (L*H) d M x y r data.conductor hc hd data.positive
  exact .andI (.andI h.andE₁ c) h.andE₂

#print axioms common_input
#print axioms common_product
#print axioms common_column

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
