import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableAddress
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedNormalization
import IPRADerivations.Foundations.SequenceEntries

/-! # Storing a rectangular matrix of constant polynomials

Each entry of the matrix occupies one slot in a row-major segment.
Normalizing its polynomial recodes only the last coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.RationalConstantMatrix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length stores packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMonicReduction (singleton singleton_length subst_singleton)
open RationalArithmetic (recode subst_recode)
open RationalGaussianEmbedding (scalar_recode_zero)
open RationalPolynomialBuffersGaussianEmbedding
  (normalized subst_normalized normalized_at canonicalBody padBody padData)
open TableAddress (packed addresses stored_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B h k i j L o d m : PTm n}

private def constantBody : PTm 3 :=
  buffer (cell (fstT (var 2)) (var 0) (var 1)) (sndT (var 2))

def segment (B h k d : PTm n) := packed constantBody h k (pairT B d)

ipra_subst segment [TableAddress.subst_packed]

theorem segment_length (B h k d : PTm n) :
    Γ ⊢[PRAAx] length (segment B h k d) ≐ h*k := TableAddress.packed_length _ _ _ _

theorem stored_buffer (s : Γ ⊢[PRAAx] stores L o (segment B h k d))
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    let a := cell (addresses o h k) i j
    Γ ⊢[PRAAx] lt a (length L) ⋏ entry L a ≐ buffer (cell B i j) d := by
  have r := stored_cell s hi hj
  refine .andI r.andE₁ (r.andE₂.eqTrans ?_)
  ipra_eval [constantBody]

private theorem recoded_at (a : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ d)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (normalized (buffer a d) m) i ≐ entry (buffer (recode a) d) i := by
  refine (normalized_at _ _ _ hi).eqTrans ?_
  ipra_cases (lt_or_le i d) as [early,late] with [hm,hi]
  · ipra_rw [buffer_before a d i early] using [subst_recode]
    exact scalar_recode_zero.eqTrans (buffer_before _ _ _ early).eqSymm
  · have e := le_antisymm (Common.le_of_lt_succ (lt_congr (.eqRefl _) hm hi)) late
    ipra_rw [e,buffer_last a d,buffer_last (recode a) d] using [subst_entry,subst_recode]

theorem normalized_buffer (a d : PTm n) :
    Γ ⊢[PRAAx] normalized (buffer a d) (succ d) ≐ buffer (recode a) d := by
  have len := (congrAdd (Γ := Γ) (.eqRefl d) (singleton_length (recode a))).eqTrans
    (succ_eq_add_one d).eqSymm
  ipra_rw [← len] using [subst_normalized]
  refine packed_vectors_eq_of_entries (d + length (singleton (recode a))) _ _
    ⟨canonicalBody,buffer a d,rfl⟩ ⟨padBody,padData (singleton (recode a)) d,rfl⟩ ?_
  ipra_enter [hi] with [len] using [subst_length,subst_singleton,subst_recode,subst_entry,
    subst_normalized,subst_buffer]
  exact recoded_at _ len hi

#print axioms stored_buffer
#print axioms normalized_buffer

end LeanProofs.IPRA.Analysis.RationalConstantMatrix
