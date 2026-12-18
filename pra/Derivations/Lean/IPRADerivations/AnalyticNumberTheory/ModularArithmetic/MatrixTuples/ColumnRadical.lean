import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryIdentity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryBlocks
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeTest

/-! # Two-block unipotent radicals in the single-place enumeration

Use the free upper-right block X to enumerate the matrices
[[I,X],[0,I]]. They are all supported on the linear polynomial
X − 1, so no group membership test or filtering is necessary. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (test_of_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field groupWord groupRank subst_groupRank survivors word_rank)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix linear_one primarySupport subst_primarySupport primary_unit)
open PackedRectangle (unit subst_unit triangular subst_triangular triangular_lt homSupport_copies)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b : PTm n}

def radicalCode (p N b X : PTm n) :=
  triangular p N b (monus N b) (unit p b) X (unit p (monus N b))

def radicalRank (p N b X : PTm n) :=
  groupRank p N one (matrix p N (radicalCode p N b X))

def radicalAt : PTm 2 :=
  radicalRank (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def radicalData (p N b : PTm n) := pairT p (pairT N b)

ipra_subst radicalCode [subst_triangular,subst_unit]
ipra_subst radicalRank [subst_groupRank,subst_matrix,subst_radicalCode]
ipra_subst radicalData

theorem radical_at (p N b X : PTm n) :
    Γ ⊢[PRAAx] inst2 radicalAt X (radicalData p N b) ≐ radicalRank p N b X := by
  ipra_eval [radicalAt,radicalData,subst_radicalRank]

theorem radical_prime (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] le one (ap1 primeCode p) :=
  le_congr (.eqRefl one) (test_of_prime hf.andE₂.andE₂).eqSymm (le_refl one)

theorem linear_nonzero (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] neg (one ≐ one ⋏ monus p one ≐ zero) := by
  ipra_enter [e] with [hp]
  have pos := Common.one_le_monus_of_lt one p hp
  exact one_ne_zero _ (le_antisymm (le_congr (.eqRefl _) e.andE₂ pos) (zero_le _))

theorem radical_block (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] blockCode p N b (standard p one (monus p one) N) (unit p (monus N b)) X ≐
      radicalCode p N b X := by
  have e := blockCode_copies (Γ := Γ) (companionMatrix p one (monus p one))
    (unit p (monus N b)) X hf.andE₁ (le_refl one) hb
  ipra_rw [one_mul N,one_mul b,linear_copies b (radical_prime hf)] at e using
    [subst_blockCode,subst_triangular,subst_unit]
  exact e

theorem radical_support (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] primarySupport p N N one (monus p one) (radicalCode p N b X) ≐ one := by
  have hp := radical_prime hf
  have e := primary_block_support (Γ := Γ) (unit p (monus N b)) X (linear_one hp) hb
  ipra_rw [one_mul N,one_mul b,radical_block X hf hb] at e using
    [subst_primarySupport,subst_blockCode,subst_unit]
  refine e.eqTrans ?_
  have h : Γ ⊢[PRAAx] primarySupport p N (one*monus N b) one (monus p one)
      (PackedRectangle.copies p one (monus N b) (companionMatrix p one (monus p one))) ≐ one :=
    homSupport_copies _ _ _ hf.andE₁ (le_refl _)
  ipra_rw [one_mul,linear_copies _ hp] at h using [subst_primarySupport]
  exact h

theorem radical_rank (X : PTm n) (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] lt (radicalRank p N b X) (survivors p N one) ⋏
      packedWord p N (radicalRank p N b X) ≐ radicalCode p N b X := by
  have full := primary_unit (linear_one (radical_prime hf)) (linear_nonzero hf.andE₁)
    (radical_support X hf hb)
  have h := word_rank _ _ _ _ hf
    (matrix_belongs hf (independent_of_frame hf.andE₁ (le_refl _) full))
  refine .andI h.andE₁ ?_
  unfold packedWord radicalRank
  ipra_rw [h.andE₂] using [subst_code]
  exact code_matrix hf.andE₁ hf.andE₂.andE₁
    (triangular_lt _ _ _ (le_trans Common.one_le_two hf.andE₁) (eq_add_of_le hb))

#print axioms radical_at
#print axioms radical_prime
#print axioms linear_nonzero
#print axioms radical_block
#print axioms radical_support
#print axioms radical_rank

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
