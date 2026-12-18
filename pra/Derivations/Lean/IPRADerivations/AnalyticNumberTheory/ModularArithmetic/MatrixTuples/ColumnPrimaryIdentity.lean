import IPRADerivations.Algebra.FiniteFields.Words.CompanionOne
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIdentity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimarySeparation

/-! # The primary weights at the identity

Only X − 1 contributes. Its value is the alternating product
through N − 1 in the base field. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test pw_one_eq)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field first_word)
open LeanProofs.IPRA.Algebra.FiniteFields
  (linear_one companion_one companionMatrix primarySupport subst_primarySupport primary_copies subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.FrameMoments (alternatingProduct subst_alternatingProduct)
open PackedRectangle (unit subst_unit copies copies_unit subst_copies homSupport_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H : PTm n}

theorem packedWord_zero (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] packedWord p N zero ≐ unit p N := by
  have a := prime_of_test hp
  have hf : Γ ⊢[PRAAx] field p N := .andI a.andE₁ (.andI hn a)
  unfold packedWord
  ipra_rw [first_word _ _ _ hf] using [subst_code]
  exact code_identity a.andE₁ hn

theorem linear_copies (N : PTm n) (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p)) :
    Γ ⊢[PRAAx] copies p one N (companionMatrix p one (monus p one)) ≐ unit p N := by
  ipra_rw [companion_one hp,copies_unit _ (prime_of_test hp).andE₁ (le_refl one),one_mul]
    using [subst_unit,subst_copies]

theorem identity_support (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] primarySupport p N N one (monus p one) (packedWord p N zero) ≐ one := by
  have a : Γ ⊢[PRAAx] primarySupport p N (one*N) one (monus p one)
      (copies p one N (companionMatrix p one (monus p one))) ≐ one :=
    homSupport_copies _ _ _ (prime_of_test hp).andE₁ (le_refl one)
  ipra_rw [one_mul,linear_copies _ hp] at a using [subst_primarySupport]
  ipra_rw [packedWord_zero hp hn] using [subst_primarySupport]
  exact a

theorem primary_zero (S : PTm n) (hp : Γ ⊢[PRAAx] le one (ap1 primeCode p))
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (primary.val zero (inputs p N one S (monus p one))) (alternatingProduct p (pred N)) := by
  have a := primary_copies N (linear_one hp)
  ipra_rw [one_mul,linear_copies _ hp,pw_one_eq] at a using [ZT.subst_eq,subst_primaryValue,subst_alternatingProduct]
  have b := primary_at (Γ := Γ) p N one S (monus p one) zero
  ipra_rw [packedWord_zero hp hn] at b using [ZT.subst_eq,subst_primaryValue]
  exact ZT.derive ((ZT.toZ_eq b).trans (ZT.toZ_eq a))

theorem primary_zero_other (S : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] le one N) (v : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ monus p one)) :
    Γ ⊢[PRAAx] ZT.eq (primary.val zero (inputs p N d S H)) (ZT.ofNat zero) :=
  primary_excluded S h (linear_one h.andE₁) hn v (identity_support h.andE₁ hn)

#print axioms primary_zero
#print axioms primary_zero_other

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
