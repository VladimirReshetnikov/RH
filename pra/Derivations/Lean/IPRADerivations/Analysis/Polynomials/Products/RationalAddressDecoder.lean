import IPRADerivations.Analysis.Polynomials.Products.RationalIdentityLookup
import IPRADerivations.Foundations.SequenceTruncation

/-! # Represent the entire domain of the coefficient decoder

The coefficient decoder reduces indices modulo one more than the
length of its input. Materialize exactly this many entries and use
the identity dictionary on them. All resulting indices are in range
and even an initially out-of-range lookup returns its original value. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Analysis.RationalAddressMap

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (prefixThrough subst_prefixThrough prefix_through_entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalAddressScale (read read_in_range)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k i j : PTm n}

def decoderList (L : PTm n) := prefixThrough L (length L)

ipra_subst decoderList [subst_prefixThrough,subst_length]

theorem decoder_length (L : PTm n) :
    Γ ⊢[PRAAx] length (decoderList L) ≐ succ (length L) :=
  sequence_length _ _ _

theorem decoder_nonempty (L : PTm n) :
    Γ ⊢[PRAAx] le one (length (decoderList L)) :=
  le_congr (.eqRefl _) (decoder_length _).eqSymm (Common.one_le_succ _)

theorem decoder_read (L i : PTm n) :
    let A := decoderList L
    let B := redirect (indexPool (length A)) (identity (length A))
    Γ ⊢[PRAAx] read A (get B i) ≐ read L i := by
  intro A B
  have h : Γ ⊢[PRAAx] get B i ≐ rem i (succ (length L)) :=
    (identity_lookup_at i (decoder_nonempty L)).eqTrans (congrAp2 _ (.eqRefl _) (decoder_length _))
  have r := (div_mod_at (Γ := Γ) (x := i) (.eqRefl (succ (length L)))).andE₂
  exact (read_in_range (lt_congr h.eqSymm (decoder_length L).eqSymm r)).eqTrans
    ((entry_congr (.eqRefl _) h).eqTrans (prefix_through_entry (Common.le_of_lt_succ r)))

theorem decoder_matrix (L U : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    let A := decoderList L
    let B := redirect (indexPool (length A)) (identity (length A))
    Γ ⊢[PRAAx] read A (cell (matrix B U h k) i j) ≐ read L (cell U i j) := by
  intro A B
  ipra_rw [matrix_at B U _ _ _ _ hi hj] using [RationalAddressScale.subst_read]
  exact decoder_read _ _

#print axioms decoder_nonempty
#print axioms decoder_read
#print axioms decoder_matrix

end LeanProofs.IPRA.Analysis.RationalAddressMap
