import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMass

/-! # The support estimate is independent of the sampling label

The support weights read exactly one column of the selected rational
matrix. Installing that column leaves the projection coefficients and
the individual response estimates unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (subst_table)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalSyntheticBounds (qL1_congr)
open GaussianScalarColumnSelection (cell_congr)
open RationalArgmin (rationalEq_congr rationalLE rationalLE_congr)
open RationalConstantMatrix (segment subst_segment)
open RationalFiniteSum (sum_ext)
open RationalTableExt (table_ext sameCells sameList)
open TableAddress (addresses subst_addresses)
open TerminalGeneratorProjection (subst_target)
open TerminalRestrictedPaths (weight_at subst_weights values value_at subst_values)
open TerminalRestrictedResponse (tests responses)
open TerminalThetaPolynomial (template_parts)
open TerminalWeightedRow (mass_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L m i r j o Y X G : PTm n}

theorem attached_mass (F u U N G : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m))) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] TerminalRestrictedMass.size (attached (pool F m L u) U (addresses o X r) N G X j) m i X ≐
      RationalColumnMass.mass Y X j := by
  unfold TerminalRestrictedMass.size TerminalWeightedRow.mass RationalColumnMass.mass
  apply sum_ext
  ipra_enter [hx] with [hi,stored,hj] using
    [subst_weights,subst_attached,subst_pool,subst_addresses,subst_stores,subst_segment]
  ipra_scope x sh Δ shifting [F,u,U,N,G,L,m,r,o,j]
  have e := (weight_at _ _ _ _ x hx).eqTrans
    ((target_congr _ _ (attached_support (pool F' m' L' u') U' (addresses o' _ r') N' G' j' hx)).eqTrans
      (support_target F' u' hi stored hx hj))
  exact rationalEq_congr ((mass_at _ _).eqTrans
    ((qL1_congr e).eqTrans (RationalColumnMass.body_at _ _ _).eqSymm)).eqSymm (.eqRefl _) (.eqRefl _)

theorem attached_coefficients (W U V m i N G X j : PTm n)
    (h : Γ ⊢[PRAAx] TerminalRestrictedMetric.coefficients (selected W U N G X) m i G) :
    Γ ⊢[PRAAx] TerminalRestrictedMetric.coefficients (attached W U V N G X j) m i G := by
  unfold TerminalRestrictedMetric.coefficients
  ipra_enter [ht] with [h] using [subst_attached,subst_bounded,subst_target,subst_cell,subst_selected,
    TerminalRestrictedMetric.subst_coefficients,TerminalThetaPolynomial.subst_group]
  ipra_scope t sh Δ shifting [W,U,V,N,G,X,j]
  have e := (read_group W' _ N' G' X' t ht).eqTrans
    ((get_congr W' (cell_congr (template_parts U' V' X' j').andE₂.andE₁ (.eqRefl _) (.eqRefl _))).eqTrans
      (read_group W' U' N' G' X' t ht).eqSymm)
  ipra_rw [e] using [subst_target,subst_bounded]
  ipra_specialize h at t as bound with [ht] using [TerminalRestrictedMetric.coefficients]
  exact bound

private theorem attached_values {t : PTm n} (W U V m i N X j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] values (attached W U V N G X j) m i N X t ≐ values (selected W U N G X) m i N X t := by
  apply table_ext
  unfold sameCells sameList
  ipra_enter [hy,hx] with [ht] using [subst_entry,subst_table,subst_attached,subst_selected]
  ipra_scope [y,x] sh Δ shifting [W,U,V,m,i,N,G,X,t,j]
  have e := (read_response W' _ N' G' X' t' x y ht hx hy).eqTrans
    ((get_congr W' (cell_congr (entry_congr (template_parts U' V' X' j').andE₁ (.eqRefl _))
      (.eqRefl _) (.eqRefl _))).eqTrans (read_response W' U' N' G' X' t' x y ht hx hy).eqSymm)
  exact (value_at _ m' i' _ _ t' _ _ hy hx).eqTrans
    ((target_congr _ _ e).eqTrans (value_at _ _ _ _ _ _ _ _ hy hx).eqSymm)

theorem attached_tests (E W U V m i b N G X j R : PTm n)
    (h : Γ ⊢[PRAAx] tests E (selected W U N G X) m i b N G X R) :
    Γ ⊢[PRAAx] tests E (attached W U V N G X j) m i b N G X R := by
  unfold tests responses
  ipra_enter [ht,hx] with [h] using
    [subst_selected,subst_attached,TerminalRestrictedResponse.subst_cost,TerminalRestrictedResponse.subst_tests]
  ipra_scope [t,x] sh Δ shifting [W,U,V,m,i,N,X,j]
  unfold TerminalRestrictedResponse.cost TerminalRestrictedPaths.paths
  ipra_rw [attached_values W' U' V' m' i' N' X' j' ht] using
    [TerminalRowGramDiagonal.subst_diagonalValue,TerminalFillingValueRows.subst_valueRows,
      RationalArgmin.subst_rationalLE]
  ipra_specialize h at t as a with [ht] using [tests]
  ipra_specialize a at x as bound with [hx] using [responses]
  exact bound

#print axioms attached_mass
#print axioms attached_coefficients
#print axioms attached_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
