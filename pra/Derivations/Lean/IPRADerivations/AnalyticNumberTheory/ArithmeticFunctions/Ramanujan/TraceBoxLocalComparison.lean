import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCommonProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticPatchedColumns

/-! # Local support under a change of translated operator

First reduce the patched operator congruence to congruence of the
chosen output column at the support modulus. Local multiplier tests
are equivalent to row tests on that patched column, which depend
only on its residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (norm_square)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (moved movedInverse operator operatorArgs outputArgs targetField sourceField)
open LeanProofs.IPRA.QBody (rectMod patch blocks patch_blocks_mod rect_mod_parts)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_entries_congr (A B : QBody) (L T P H M k x z : PTm n) (π : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M k π)
    (e : let S := P*(H*(M*M))
         Γ ⊢[PRAAx] rectMod (patch A) (patch B) S L (phi P) (pairT S x) (pairT S z)) :
    let S := P*(H*(M*M))
    let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
    Γ ⊢[PRAAx] Fm.iff (localEntries A.re A.im L T P S x η) (localEntries B.re B.im L T P S z η) := by
  intro S η
  have hs := data.modulus_positive hh
  have bridge (F : QBody) (u : PTm n) :=
    (local_entries F.re F.im L T P k S u η data.conductor data.annihilator).iffTrans
      (entry_support F.re F.im L T P (M*M) k S u η data.conductor hs
        (norm_square _ _ _ _ data.norm_eq) data.coprime data.annihilator).iffSymm
  have h := rect_mod_parts (patch A) (patch B) S L (phi P) (pairT S x) (pairT S z) e
  exact (bridge A x).iffTrans ((rowTests_mod _ _ _ _ L T P S _ _ η
    data.conductor hs h.andE₁ h.andE₂).iffTrans (bridge B z).iffSymm)

def translatedBlocks (f g : PTm 2) (X Y W : QBody) :=
  blocks (operator (movedInverse f X targetField sourceField) (moved g Y sourceField targetField)) W

def translatedOutputArgs (T P U V a C d M x r y : PTm n) :=
  outputArgs T P U V (translatedFrame T P U V a (workingModulus P C d M) x) r y

def translatedSupport (f g : PTm 2) (X Y W : QBody) (T P U V a C d M x r y : PTm n) (π : QT n) :=
  let S := P*(C*d*(M*M))
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  let A := translatedBlocks f g X Y W
  localEntries A.re A.im (U*V) T P S (translatedOutputArgs T P U V a C d M x r y) η

theorem translated_blocks_mod (f g f' g' : PTm 2) (X Y X' Y' W : QBody)
    (T P U V a C d M x z r y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one C)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one M)
    (e : let K := workingModulus P C d M
         let N := U*V*phi P
         Γ ⊢[PRAAx] rectMod (translatedOperator f g X Y) (translatedOperator f' g' X' Y') K N N
           (translatedArgs T P U V a K x) (translatedArgs T P U V a K z)) :
    let S := P*(C*d*(M*M))
    Γ ⊢[PRAAx] rectMod (patch (translatedBlocks f g X Y W)) (patch (translatedBlocks f' g' X' Y' W))
      S (U*V) (phi P) (pairT S (translatedOutputArgs T P U V a C d M x r y))
      (pairT S (translatedOutputArgs T P U V a C d M z r y)) := by
  let K := workingModulus P C d M
  let Z := fun u => translatedFrame T P U V a K u
  let A := operator (movedInverse f X targetField sourceField) (moved g Y sourceField targetField)
  let B := operator (movedInverse f' X' targetField sourceField) (moved g' Y' sourceField targetField)
  have hk := digit_modulus_positive P C _ hp hc (working_base_positive d M hd hm)
  have hs := Common.one_le_mul _ _ hp
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hd) (Common.one_le_mul _ _ hm hm))
  exact patch_blocks_mod A B W (-ZT.ofNat T) (ZT.ofNat one) (U*V) (phi P) (U*V*phi P) r K
    (P*(C*d*(M*M))) (operatorArgs T P U V (Z x)) (operatorArgs T P U V (Z z)) y hk hs
    (support_dvd_working P C d M) e

theorem translated_support_congr (f g f' g' : PTm 2) (X Y X' Y' W : QBody)
    (T P U V a C d M k x z r y : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d) (data : LevelData Γ T P M k π)
    (e : let K := workingModulus P C d M
         let N := U*V*phi P
         Γ ⊢[PRAAx] rectMod (translatedOperator f g X Y) (translatedOperator f' g' X' Y') K N N
           (translatedArgs T P U V a K x) (translatedArgs T P U V a K z)) :
    Γ ⊢[PRAAx] Fm.iff (translatedSupport f g X Y W T P U V a C d M x r y π)
      (translatedSupport f' g' X' Y' W T P U V a C d M z r y π) := by
  have h := translated_blocks_mod f g f' g' X Y X' Y' W T P U V a C d M x z r y
    data.conductor hc hd data.positive e
  exact local_entries_congr (translatedBlocks f g X Y W) (translatedBlocks f' g' X' Y' W)
    (U*V) T P (C*d) M k (translatedOutputArgs T P U V a C d M x r y)
    (translatedOutputArgs T P U V a C d M z r y) π (Common.one_le_mul C d hc hd) data h

#print axioms local_entries_congr
#print axioms translated_blocks_mod
#print axioms translated_support_congr

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
