import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIdentityFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnEntries
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicTables

/-! # Unit entry bound for the negacyclic multiplication tables

The columns are signed standard vectors. Their common entry bound
survives both the choice of sign and the reduction of the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open RationalBlockTriangular (matNeg subst_matNeg matNeg_at)
open RationalDeterminantFamily (boundedEntries)
open RationalEmbeddedLength
open RationalGaussianEmbedding (embed_congr embed_negative subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A h m J : PTm n}

theorem RationalEmbeddedLength.entries_neg (ha : Γ ⊢[PRAAx] entries A h m J) :
    Γ ⊢[PRAAx] entries (matNeg A h m) h m J := by
  unfold entries column
  ipra_enter [hj,hi] with [ha] using [subst_cell,subst_embed,subst_bounded,subst_matNeg,subst_entries]
  ipra_scope [_,_] sh _
  have eq := (embed_congr (matNeg_at (sh A) _ _ _ _ hi hj)).eqTrans (embed_negative _)
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative _ _ _ (le_refl one) (entries_at ha hi hj))

namespace RationalNegacyclic

theorem power_entries (t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] entries (power h t) h one one := by
  have col := entries_colVec (identity_entries h (le_refl one))
    (div_mod_at (x := t) (Common.pos_of_one_le hh)).andE₂
  unfold power signed
  ipra_rcases par_cases (quo t h) as even | odd with [col]
  · ipra_rw [sel_zero even] using [subst_entries]
    exact col
  · ipra_rw [sel_one odd] using [subst_entries]
    exact entries_neg col

theorem shift_entries (h t : PTm n) : Γ ⊢[PRAAx] entries (shiftMatrix h t) h h one := by
  unfold entries
  ipra_enter [hj] using [subst_column,subst_shiftMatrix]
  exact column_of_colVec (entries_congr (shift_col _ hj)
    (power_entries _ (lt_of_le_of_lt (zero_le _) hj)))

theorem basis_entries (h : PTm n) : Γ ⊢[PRAAx] boundedEntries (basis h) h h one := by
  unfold boundedEntries
  ipra_enter [hi] using [subst_entries,subst_entry,subst_basis]
  ipra_rw [basis_at hi] using [subst_entries]
  exact shift_entries _ _

#print axioms entries_neg
#print axioms power_entries
#print axioms basis_entries

end RationalNegacyclic

end LeanProofs.IPRA.Analysis
