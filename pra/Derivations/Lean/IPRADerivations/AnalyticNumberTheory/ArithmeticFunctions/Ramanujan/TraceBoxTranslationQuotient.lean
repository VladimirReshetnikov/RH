import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetWord
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationIndex

/-! # Equality of indices detects agreement of the full regular actions

Only the coefficients of the constant columns are stored. Their
indices distinguish the complete matrices at all prime powers of K.
Here the equivalence relation is reduction modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (frameArgs target local_word_iff_target)
open LeanProofs.IPRA.QBody (localRect)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameActions (X Y R S : QBody) (T P U V a K x y : PTm n) :=
  let z := translatedFrame T P U V a K x
  let w := translatedFrame T P U V a K y
  localRect (target X) (target R) K (U*phi P) (U*phi P) (frameArgs P U V z) (frameArgs P U V w) ⋏
    localRect (target Y) (target S) K (V*phi P) (V*phi P) (frameArgs P V U z) (frameArgs P V U w)

theorem words_iff_actions (X Y R S : QBody) (T P U V a K x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (localWords X Y T P U V a K x ≐ localWords R S T P U V a K y)
      (sameActions X Y R S T P U V a K x y) := by
  let z := translatedFrame T P U V a K x
  let w := translatedFrame T P U V a K y
  have f := local_word_iff_target X R P U V z w K hp hk
  have g := local_word_iff_target Y S P V U z w K hp hk
  refine .iffI ?_ ?_
  · ipra_enter [h] with [f,g]
    have e := pair_components h
    exact .andI (f.iffMp e.andE₁) (g.iffMp e.andE₂)
  · ipra_enter [h] with [f,g]
    exact congrPairT (f.iffMpr h.andE₁) (g.iffMpr h.andE₂)

theorem index_iff_actions (X Y R S : QBody) (T P U V a L H K x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] unitaryFactors X Y T P U V a L H K x)
    (k : Γ ⊢[PRAAx] unitaryFactors R S T P U V a L H K y) :
    Γ ⊢[PRAAx] Fm.iff
      (translationIndex X Y T P U V a L H K x ≐ translationIndex R S T P U V a L H K y)
      (sameActions X Y R S T P U V a K x y) :=
  (index_iff_words X Y R S T P U V a L H K x y hp hk h k).iffTrans
    (words_iff_actions X Y R S T P U V a K x y hp hk)

def translationQuotient (X Y : QBody) (T P U V a L H K x r : PTm n) :=
  let size := translationCount T P U V a L H K
  let i := translationIndex X Y T P U V a L H K x
  let w := translationRep T P U V a L H K r
  unitaryFactors X Y T P U V a L H K x ⟶
    lt i size ⋏ (lt r size ⟶ unitaryFactors residueLeft residueRight T P U V a L H K w ⋏
      Fm.iff (i ≐ r) (sameActions X Y residueLeft residueRight T P U V a K x w))

theorem translation_quotient (X Y : QBody) (T P U V a L H K x r : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] translationQuotient X Y T P U V a L H K x r := by
  unfold translationQuotient
  ipra_enter [h] with [hp,hk]
  refine .andI (translation_rank X Y T P U V a L H K x hp hk h).andE₁ ?_
  ipra_enter [hr] with [hp,hk,h]
  have s := translation_at T P U V a L H K r hp hk hr
  have e := index_iff_actions X Y residueLeft residueRight T P U V a L H K x _ hp hk h s.andE₁
  have v := s.andE₂.andE₂
  exact .andI s.andE₁ (.iffI (.impI (e.wk.iffMp (Prf.hyp0.eqTrans v.eqSymm.wk)))
    (.impI ((e.wk.iffMpr .hyp0).eqTrans v.wk)))

theorem translation_quotient_closed (X Y : QBody) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      (translationQuotient X Y (var 0) (succ (var 1)) (var 2) (var 3) (var 4)
        (var 5) (var 6) (succ (var 7)) (var 8) (var 9)) :=
  closeUniv 10 (translation_quotient X Y _ _ _ _ _ _ _ _ _ _
    (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms words_iff_actions
#print axioms index_iff_actions
#print axioms translation_quotient
#print axioms translation_quotient_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
