import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryScale
import IPRADerivations.Analysis.Polynomials.Products.RationalAddressDecoder
import IPRADerivations.Analysis.Polynomials.Products.RationalAddressPrefix

/-! The coefficient matrices obtained from a nonempty binary dictionary
have global multiplier one and nonpositive local exponents. There is no
restriction on the tables of addresses or the number of lookups. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAddressScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_past_end)
open LeanProofs.IPRA.Foundations.SequencePrefix (prefix_through_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAddressMap (decoderList subst_decoderList decoder_length)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixValuation
open RationalPrimeValuation (value subst_value)
open RationalPrimeValuationOrder (value_one zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L m i j p : PTm n}

def binaryList (L m : PTm n) :=
  le one (length L) ⋏ binaryMatrix L (length L) m

ipra_subst binaryList [subst_length,subst_binaryMatrix]

theorem binary_list_at (i : PTm n) (h : Γ ⊢[PRAAx] binaryList L m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] binaryEntry (entry (entry L i) j) := by
  ipra_cases lt_or_le i (length L) as [early,late] with [h,hj]
  · exact binary_at h.andE₂ early hj
  ipra_rw [entry_past_end late] using [subst_binaryEntry,subst_entry]
  exact binary_at h.andE₂ (Common.pred_lt (Common.pos_of_one_le h.andE₁)) hj

theorem binary_decoder (h : Γ ⊢[PRAAx] binaryList L m) :
    Γ ⊢[PRAAx] binaryList (decoderList L) m := by
  refine .andI (RationalAddressMap.decoder_nonempty L) ?_
  unfold binaryMatrix binaryRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_binaryEntry,subst_binaryList,
    subst_length,subst_decoderList]
  have e := Common.le_of_lt_succ (lt_congr (.eqRefl _) (decoder_length _) hi)
  ipra_scope [i,j] sh Δ
  unfold cell decoderList
  ipra_rw [prefix_through_entry (A := sh L) e] using [subst_binaryEntry,subst_entry]
  exact binary_list_at _ h hj

theorem binary_matrix (f : PTm 2) (y d h k : PTm n) (a : Γ ⊢[PRAAx] binaryList L m) :
    Γ ⊢[PRAAx] binaryMatrix (matrix f L m y d h k) (d*h*k) m := by
  unfold binaryMatrix binaryRow
  ipra_enter [hi,hj] with [a] using [subst_cell,subst_binaryEntry,subst_binaryList,subst_matrix]
  ipra_rw [matrix_cell f _ _ hi hj] using [subst_binaryEntry]
  exact binary_list_at _ a hj

theorem content_binary (f : PTm 2) (y d h k : PTm n) (a : Γ ⊢[PRAAx] binaryList L m) :
    Γ ⊢[PRAAx] content f L m y d h k ≐ scalarOne :=
  globalScale_binary (binary_matrix f y d h k a)

theorem exponent_binary (f : PTm 2) (y d h k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] binaryList L m) :
    Γ ⊢[PRAAx] zle (exponent f L m y p d h k) (ZT.ofNat zero) := by
  have b : Γ ⊢[PRAAx] ZT.eq (value p (content f L m y d h k)) (ZT.ofNat zero) := by
    ipra_rw [content_binary f y d h k a] using [ZT.eq,subst_value]
    exact (value_one p hp).andE₂
  exact zle_congr (ZT.derive rfl) b (globalScale_bound _ _ _ hp)

#print axioms binary_decoder
#print axioms content_binary
#print axioms exponent_binary

end LeanProofs.IPRA.Analysis.RationalAddressScale
