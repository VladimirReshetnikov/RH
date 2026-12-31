import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxResidueDecoding
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxResidueUnitary

/-! # Bounded tables for cleared translations

The two words encode all local coefficients simultaneously. The
decoded pair agrees with the original pair at every prime power,
and testing the decoded matrices modulo K is equivalent to the
original family of local unitary tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.QBody (localWord local_word_bound local_word_iff localRect)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordLimit (P K m : PTm n) := pw K (m*m*phi P+m*m*phi P)

def translationCodes (X Y : QBody) (T P U V a L H K x : PTm n) :=
  let z := translatedFrame T P U V a K x
  let b := localWord X K (U*U) (phi P) z
  let c := localWord Y K (V*V) (phi P) z
  let w := translatedFrame T P U V a K (pairT b c)
  lt b (wordLimit P K U) ⋏ lt c (wordLimit P K V) ⋏
    localRect X residueLeft K (U*U) (phi P) z w ⋏
    localRect Y residueRight K (V*V) (phi P) z w ⋏
    Fm.iff (unitaryFactors X Y T P U V a L H K x) (readerTests T P U V a L H K b c K zero)

theorem translation_codes (X Y : QBody) (T P U V a L H K x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] translationCodes X Y T P U V a L H K x := by
  let z := translatedFrame T P U V a K x
  let b := localWord X K (U*U) (phi P) z
  let c := localWord Y K (V*V) (phi P) z
  have hb := local_word_bound X K (U*U) (phi P) z hk
  have hc := local_word_bound Y K (V*V) (phi P) z hk
  have r := (read_local_word (var 0) T P U V a K b c (U*U) hk hb).eqSymm
  have s := (read_local_word (var 1) T P U V a K b c (V*V) hk hc).eqSymm
  have h := unitary_word_iff X Y residueLeft residueRight T P U V a L H K x (pairT b c) hp hk r s
  exact .andI hb (.andI hc (.andI ((local_word_iff _ _ _ _ _ _ _ hk).iffMp r)
    (.andI ((local_word_iff _ _ _ _ _ _ _ hk).iffMp s)
      (h.iffTrans (reader_tests_iff T P U V a L H K b c hp hk)))))

theorem translation_codes_closed (X Y : QBody) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
      (translationCodes X Y (var 0) (succ (var 1)) (var 2) (var 3) (var 4)
        (var 5) (var 6) (succ (var 7)) (var 8)) :=
  closeUniv 9 (translation_codes X Y _ _ _ _ _ _ _ _ _ (Common.one_le_succ _) (Common.one_le_succ _))

#print axioms translation_codes
#print axioms translation_codes_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
