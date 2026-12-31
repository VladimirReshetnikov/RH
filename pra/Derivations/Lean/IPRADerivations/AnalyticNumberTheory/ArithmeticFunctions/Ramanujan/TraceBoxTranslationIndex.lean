import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationList

/-! # Indices of admissible local translations

Selection at the index of an admissible family returns its two
residue words. Every index in range gives an admissible family,
whose index is the original index. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (frameArgs diagonalArgs)
open LeanProofs.IPRA.QBody (localWord subst_localWord)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translationRep (T P U V a L H K r : PTm n) :=
  let x := selectTranslation T P U V a L H K r
  pairT (quo x (wordLimit P K V)) (rem x (wordLimit P K V))

def localWords (X Y : QBody) (T P U V a K x : PTm n) :=
  let z := translatedFrame T P U V a K x
  pairT (localWord X K (U*U) (phi P) z) (localWord Y K (V*V) (phi P) z)

def translationIndex (X Y : QBody) (T P U V a L H K x : PTm n) :=
  let z := translatedFrame T P U V a K x
  wordRank T P U V a L H K (localWord X K (U*U) (phi P) z) (localWord Y K (V*V) (phi P) z)

ipra_subst translationRep [subst_pairT,quo,rem,subst_ap2,subst_selectTranslation,subst_wordLimit]
ipra_subst localWords [subst_pairT,subst_localWord,phi,translatedFrame,frameArgs,diagonalArgs]
ipra_subst translationIndex [subst_wordRank,subst_pairT,subst_localWord,phi,
  translatedFrame,frameArgs,diagonalArgs]

theorem index_of_words (X Y X' Y' : QBody) (T P U V a L H K x y : PTm n)
    (h : Γ ⊢[PRAAx] localWords X Y T P U V a K x ≐ localWords X' Y' T P U V a K y) :
    Γ ⊢[PRAAx] translationIndex X Y T P U V a L H K x ≐
      translationIndex X' Y' T P U V a L H K y := by
  have e := pair_components h
  exact congrAp2 _ (congrAdd (congrMul e.andE₁ (.eqRefl _)) e.andE₂) (.eqRefl _)

theorem translation_rank (X Y : QBody) (T P U V a L H K x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] unitaryFactors X Y T P U V a L H K x) :
    let r := translationIndex X Y T P U V a L H K x
    Γ ⊢[PRAAx] lt r (translationCount T P U V a L H K) ⋏
      translationRep T P U V a L H K r ≐ localWords X Y T P U V a K x := by
  have u := translation_codes X Y T P U V a L H K x hp hk
  unfold translationCodes at u
  ipra_rcases u as ⟨hb,hc,_hx,_hy,ht⟩
  have e := word_rank T P U V a L H K _ _ hb hc (ht.iffMp h)
  exact .andI e.andE₁ (congrPairT e.andE₂.andE₁ e.andE₂.andE₂)

theorem translation_at (T P U V a L H K r : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] lt r (translationCount T P U V a L H K)) :
    let x := translationRep T P U V a L H K r
    Γ ⊢[PRAAx] unitaryFactors residueLeft residueRight T P U V a L H K x ⋏
      (localWords residueLeft residueRight T P U V a K x ≐ x) ⋏
      (translationIndex residueLeft residueRight T P U V a L H K x ≐ r) := by
  let v := selectTranslation T P U V a L H K r
  let b := quo v (wordLimit P K V)
  let c := rem v (wordLimit P K V)
  ipra_rcases translation_pick T P U V a L H K r hr as ⟨hb,hc,ht,e⟩
  have f := read_local_word (var 0) T P U V a K b c (U*U) hk hb
  have g := read_local_word (var 1) T P U V a K b c (V*V) hk hc
  exact .andI ((reader_tests_iff T P U V a L H K b c hp hk).iffMpr ht)
    (.andI (congrPairT f g) ((congrAp2 _ (congrAdd (congrMul f (.eqRefl _)) g)
      (.eqRefl _)).eqTrans e))

theorem index_iff_words (X Y X' Y' : QBody) (T P U V a L H K x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] unitaryFactors X Y T P U V a L H K x)
    (h' : Γ ⊢[PRAAx] unitaryFactors X' Y' T P U V a L H K y) :
    Γ ⊢[PRAAx] Fm.iff
      (translationIndex X Y T P U V a L H K x ≐ translationIndex X' Y' T P U V a L H K y)
      (localWords X Y T P U V a K x ≐ localWords X' Y' T P U V a K y) := by
  have a₁ := (translation_rank X Y T P U V a L H K x hp hk h).andE₂
  have a₂ := (translation_rank X' Y' T P U V a L H K y hp hk h').andE₂
  refine .iffI ?_ (.impI (index_of_words X Y X' Y' T P U V a L H K x y .hyp0))
  ipra_enter [e] with [a₁,a₂]
  ipra_rw [e] at a₁ using [subst_translationRep]
  exact a₁.eqSymm.eqTrans a₂

#print axioms index_iff_words
#print axioms index_of_words
#print axioms translation_rank
#print axioms translation_at

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
