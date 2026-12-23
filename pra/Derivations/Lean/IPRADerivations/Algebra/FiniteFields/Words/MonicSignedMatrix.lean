import IPRADerivations.Algebra.FiniteFields.Words.MonicScanMatrix
import IPRADerivations.Algebra.FiniteFields.Words.SignedMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalReduction

/-! # The two power blocks over a higher precision monic quotient

The same signed matrix works over both rings. Keep the label u
fixed while reducing the coefficients of Z, B and the relation.
No choice of lift of a root is needed for this comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
  (residueRelation residue_relation_section residue_relation_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d J H X x B b Z z k : PTm n}

theorem signed_matrix_lt_of_pos (d J X B L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (signedMatrix q d J X B L) (size q d (two*L)) := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  exact horizontal_lt split (scan_matrix_lt_of_pos d J X one L hq)
    (scan_matrix_lt_of_pos d J X B L hq)

theorem signed_matrix_project (L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd p q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hX : Γ ⊢[PRAAx] lt X (pw q d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hB : Γ ⊢[PRAAx] lt B (pw q d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d J H)
    (ex : Γ ⊢[PRAAx] primeWordAgreement q p d X x)
    (eb : Γ ⊢[PRAAx] primeWordAgreement q p d B b) :
    Γ ⊢[PRAAx] changeBase q p d (two*L) (signedMatrix q d J X B L) ≐
      signedMatrix p d H x b L := by
  have split : Γ ⊢[PRAAx] two*L ≐ L+L := by ipra_ring
  have l := le_trans Common.one_le_two hq
  have left := scan_matrix_project L hq hp hd hv hJ hH hX hx
    (lt_of_lt_of_le hq (le_base_pw hd)) (lt_of_lt_of_le hp (le_base_pw hd)) rel ex
    (monic_one_agreement d hq hp)
  have right := scan_matrix_project L hq hp hd hv hJ hH hX hx hB hb rel ex eb
  exact (changeBase_horizontal _ l (le_trans Common.one_le_two hp) split
    (scan_matrix_lt_of_pos d J X one L l)).eqTrans (horizontal_eq _ _ _ left right)

theorem signed_matrix_power_project (u L : PTm n) (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hk : Γ ⊢[PRAAx] le one k)
    (hZ : Γ ⊢[PRAAx] lt Z (pw (pw p k) d)) (hz : Γ ⊢[PRAAx] lt z (pw p d))
    (hB : Γ ⊢[PRAAx] lt B (pw (pw p k) d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (ez : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d Z z)
    (eb : Γ ⊢[PRAAx] primeWordAgreement (pw p k) p d B b) :
    let q := pw p k
    let J := residueRelation p q d H
    Γ ⊢[PRAAx] changeBase q p d (two*L)
      (signedMatrix q d J (WordField.power q d J Z u) B L) ≐
      signedMatrix p d H (WordField.power p d H z u) b L := by
  intro q J
  have hp := WordField.base h
  have hq := le_trans hp (le_base_pw hk)
  have hd := h.andE₂.andE₁
  have hv := Common.dvd_pw p hk
  have hH := h.andE₂.andE₂.andE₁
  have hJ := residue_relation_lt p q d H (le_trans Common.one_le_two hq)
  have rel := residue_relation_section d H (WordField.pos h) (le_base_pw hk)
  exact signed_matrix_project L hq hp hd hv hJ hH
    (monic_power_lt Z u hq hd hJ) (WordField.power_lt h z u) hB hb rel
    (monic_power_agreement u hq hp hd hv hJ hH hZ hz rel ez) eb

#print axioms signed_matrix_lt_of_pos
#print axioms signed_matrix_project
#print axioms signed_matrix_power_project

end LeanProofs.IPRA.Algebra.FiniteFields
