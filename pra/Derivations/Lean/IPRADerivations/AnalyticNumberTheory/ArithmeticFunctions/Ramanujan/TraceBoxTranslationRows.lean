import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseRows
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationBit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslationCodes

/-! # Full inverse identities for a pair of translation words

The word test checks the columns of the constant basis vector. In the
regular representation this is equivalent to the two scaled inverse
identities on every row, with the original clearing factors squared. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (adjoint orderField targetField sourceField target frameArgs diagonalArgs
    inverse_columns_iff_inverse_rows)
open LeanProofs.IPRA.QBody (inverseRows subst_inverseRows localWord)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def translationRows (T P U V a L H K b c : PTm n) :=
  let z := translatedFrame T P U V a K (pairT b c)
  let x := pairT zero (frameArgs P U V z)
  let y := pairT zero (frameArgs P V U z)
  inverseRows (target residueLeft) (target (adjoint residueLeft orderField targetField))
    (-ZT.ofNat T) (ZT.ofNat one) (ZT.ofNat L * ZT.ofNat L) K (U*phi P) x x ⋏
  inverseRows (target residueRight) (target (adjoint residueRight orderField sourceField))
    (-ZT.ofNat T) (ZT.ofNat one) (ZT.ofNat H * ZT.ofNat H) K (V*phi P) y y

ipra_subst translationRows [subst_inverseRows,translatedFrame,frameArgs,diagonalArgs,
  subst_pairT,phi,ZT.subst_neg,ZT.subst_mul,ZT.subst_ofNat]

theorem reader_tests_iff_rows (T P U V a L H K b c : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (readerTests T P U V a L H K b c K zero)
      (translationRows T P U V a L H K b c) := by
  let z := translatedFrame T P U V a K (pairT b c)
  exact .iffAnd
    (inverse_columns_iff_inverse_rows residueLeft (adjoint residueLeft orderField targetField)
      _ _ _ P U V z K zero hp hk)
    (inverse_columns_iff_inverse_rows residueRight (adjoint residueRight orderField sourceField)
      _ _ _ P V U z K zero hp hk)

theorem translation_bit_iff_rows (T P U V a L H K b c : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (neg (translationBit T P U V a L H K b c ≐ zero))
      (translationRows T P U V a L H K b c) :=
  (translation_bit T P U V a L H K b c).iffTrans
    (reader_tests_iff_rows T P U V a L H K b c hp hk)

theorem unitary_factors_iff_rows (X Y : QBody) (T P U V a L H K x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    let z := translatedFrame T P U V a K x
    let b := localWord X K (U*U) (phi P) z
    let c := localWord Y K (V*V) (phi P) z
    Γ ⊢[PRAAx] Fm.iff (unitaryFactors X Y T P U V a L H K x)
      (translationRows T P U V a L H K b c) := by
  intro z b c
  have u := translation_codes X Y T P U V a L H K x hp hk
  unfold translationCodes at u
  ipra_rcases u as ⟨_hb,_hc,_hx,_hy,h⟩
  exact h.iffTrans (reader_tests_iff_rows T P U V a L H K b c hp hk)

#print axioms subst_translationRows
#print axioms reader_tests_iff_rows
#print axioms translation_bit_iff_rows
#print axioms unitary_factors_iff_rows

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
