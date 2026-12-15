import IPRADerivations.Algebra.FiniteAlgebra.Monic.ProductReduction
import IPRADerivations.Algebra.FiniteSeries.MonicProjectionHom

/-! # Reduction of monic coefficient algebras

For any implementation reading products by packed monic division,
reduction at full width preserves multiplication with the reduced
relation. Truncation to a shorter width works when all retained
coefficients of the relation vanish after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open Coefficients CoordinateCoefficients MonicCoefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalRowMultiplicity (subst_digitRows)
open MonicProjection (lowZero subst_lowZero)

class PackedMonicCoefficients [Coefficients] : Prop where
  read_product {n : ℕ} {Γ : List (Fm PTm n)} (q D R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffMul q D R S A B ≐ residueWordVector q D (monicProductCode q D R A B)

namespace PackedMonicCoefficients

variable [Coefficients] [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_monic_mul (p Q D I R S S' A B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (hdiv : Γ ⊢[PRAAx] dvd p Q) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (vanish : Γ ⊢[PRAAx] lowZero p Q I R) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffMul Q D R S A B) ≐
      coeffMul p I zero S' (scalarVector p I one A) (scalarVector p I one B) := by
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hQ
  have upper := read_product Q D R S A B hQ (le_trans hi hD) hR
  have lower := read_product p I zero S' (scalarVector p I one A) (scalarVector p I one B)
    hp hi (pw_one_le pos I)
  ipra_rw [upper,lower] using [subst_scalarVector]
  exact project_monic_words p Q D I R A B pos big hdiv hD vanish

theorem full_product (q p F R S t A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] scalarVector p F one (coeffMul q F R S A B) ≐
      coeffMul p F (residueRelation q p F R) t (scalarVector p F one A) (scalarVector p F one B) := by
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  have upper := read_product q F R S A B hq hF hR
  have lower := read_product p F _ t (scalarVector p F one A) (scalarVector p F one B)
    hp hF (residue_relation_lt q p F R pos)
  ipra_rw [upper,lower] using [subst_scalarVector]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [pos,big,hd] using [subst_scalarVector,subst_digitRows,
    residueWordVector,subst_monicProductCode,subst_residueRelation,dvd]
  ipra_scope j sh Δ shifting [q,p,F,R,A,B]
  refine (project_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (residue_word_vector_at _ _ _ _ hj).eqSymm)
  have read := residue_word_vector_at q' F' (monicProductCode q' F' R' A' B') j hj
  exact (congrAp2 remF read (.eqRefl _)).eqTrans (full_product_digit _ _ _ _ _ _ _ big pos hd hj)

variable [MonicCoefficients] [CoordinateCoefficients]

theorem projection_hom (p Q D I R S s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R) :
    Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I) := by
  apply MonicCoefficients.projection_of_mul p Q D I R S s hp hQ hd hi hD hR
  ipra_enter with [hp,hQ,hd,hi,hD,hR,low] using [subst_homMul,dvd,subst_lowZero]
  unfold homMul
  refine (project_body _ _ _).eqTrans ?_
  exact (project_monic_mul _ _ _ _ _ _ _ _ _ hp hQ hd hi hD hR low).eqTrans
    (mul_pair_congr _ _ _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)

theorem full_hom (q p F R S t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffHom projectBody q F R S p F (residueRelation q p F R) t (pairT p F) := by
  have pos := le_trans Common.one_le_two hp
  refine .andI ?_ (.andI ?_ (.andI (project_additive p q F F pos
    (le_trans Common.one_le_two hq) hd (le_refl _)) ?_))
  · rw [coordinate_zero, coordinate_zero]
    exact (project_body _ _ _).eqTrans (project_zero _ _ _ _ (le_refl _))
  · refine (project_body _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (unit_basis p F _ t hp hF (residue_relation_lt _ _ _ _ pos)).eqSymm
    have eq := scalar_right_congr p F one (unit_basis q F R S hq hF hR)
    rw [coordinate_scale, coordinate_scale] at eq
    exact eq.eqTrans (project_basis p q F F zero hp hq (le_refl _))
  · ipra_enter with [hp,hq,hd,hF,hR] using [subst_homMul,dvd,subst_residueRelation,pw]
    unfold homMul
    refine (project_body _ _ _).eqTrans ?_
    exact (full_product _ _ _ _ _ _ _ _ hq hp hd hF hR).eqTrans
      (mul_pair_congr _ _ _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)

#print axioms project_monic_mul
#print axioms full_product
#print axioms projection_hom
#print axioms full_hom

end PackedMonicCoefficients
end LeanProofs.IPRA.Algebra.FiniteSeries
