import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIdentityFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticTables
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Foundations.BackwardViability

/-! # Entry bounds for the basis 1, w with w² = w − c -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.IntOrder (zabs_ofNat)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open RationalArithmetic (negative)
open RationalDeterminantFamily (boundedEntries)
open RationalEmbeddedLength (entries column subst_entries identity_entries)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_negative bounded_fraction_iff)
open RationalMatrixAlgebra (cell_congr)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c d A B m H : PTm n}

namespace RationalTwoByTwo

private theorem bound_of_read (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] bounded (embed b) H one) : Γ ⊢[PRAAx] bounded (embed a) H one :=
  bound_congr (embed_congr e).eqSymm (.eqRefl _) (.eqRefl _) h

theorem square_entries (ha : Γ ⊢[PRAAx] bounded (embed a) H one)
    (hb : Γ ⊢[PRAAx] bounded (embed b) H one)
    (hc : Γ ⊢[PRAAx] bounded (embed c) H one)
    (hd : Γ ⊢[PRAAx] bounded (embed d) H one) :
    Γ ⊢[PRAAx] entries (square a b c d) two two H := by
  unfold entries column
  ipra_enter [hj,hi] with [ha,hb,hc,hd] using [subst_bounded,subst_embed,subst_cell,subst_square]
  ipra_rcases bit_of_lt_two hi as iz | io with [hj,ha,hb,hc,hd]
  · ipra_rcases bit_of_lt_two hj as jz | jo with [iz,ha,hb]
    · exact bound_of_read ((cell_congr (.eqRefl _) iz jz).eqTrans (at00 _ _ _ _)) ha
    · exact bound_of_read ((cell_congr (.eqRefl _) iz jo).eqTrans (at01 _ _ _ _)) hb
  · ipra_rcases bit_of_lt_two hj as jz | jo with [io,hc,hd]
    · exact bound_of_read ((cell_congr (.eqRefl _) io jz).eqTrans (at10 _ _ _ _)) hc
    · exact bound_of_read ((cell_congr (.eqRefl _) io jo).eqTrans (at11 _ _ _ _)) hd

theorem pair_entries (ha : Γ ⊢[PRAAx] entries A m m H) (hb : Γ ⊢[PRAAx] entries B m m H) :
    Γ ⊢[PRAAx] boundedEntries (pair A B) m two H := by
  unfold boundedEntries
  ipra_enter [hi] with [ha,hb] using [subst_entries,subst_entry,subst_pair]
  ipra_scope _ sh _
  ipra_rcases bit_of_lt_two hi as l | r with [ha,hb]
  · ipra_rw [l,first (sh A) (sh B)] using [subst_entries,subst_entry]
    exact ha
  · ipra_rw [r,second (sh A) (sh B)] using [subst_entries,subst_entry]
    exact hb

#print axioms square_entries
#print axioms pair_entries

end RationalTwoByTwo

namespace RationalQuadratic

private theorem natural_bound (h : Γ ⊢[PRAAx] le a H) :
    Γ ⊢[PRAAx] bounded (embed (natCode a)) H one :=
  (bounded_fraction_iff H (le_refl one) (le_refl one) (natCode_represents a)).iffMpr
    (mul_le_mul_right one (le_congr (zabs_ofNat a).eqSymm (.eqRefl _) h))

theorem companion_entries (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] entries (companion c) two two c := by
  have neg : Γ ⊢[PRAAx] bounded (embed (negative (natCode c))) c one :=
    bound_congr (embed_negative _).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ (le_refl one) (natural_bound (le_refl c)))
  exact RationalTwoByTwo.square_entries (natural_bound (zero_le c)) neg
    (natural_bound hc) (natural_bound hc)

theorem basis_entries (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] boundedEntries (basis c) two two c :=
  RationalTwoByTwo.pair_entries (identity_entries two hc) (companion_entries hc)

#print axioms companion_entries
#print axioms basis_entries

end RationalQuadratic
end LeanProofs.IPRA.Analysis
