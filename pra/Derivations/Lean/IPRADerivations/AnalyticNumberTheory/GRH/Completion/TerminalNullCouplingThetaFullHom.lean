import IPRADerivations.Algebra.FiniteAlgebra.Monic.ProductReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection

/-! # A coefficient homomorphism at full residue width

Reduce coordinates and the packed monic relation at once.
Only divisibility of the moduli is needed for the reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation subst_residueRelation
  residue_relation_lt residue_relation_agrees full_product_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at
  pack_residue_vector_lt)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthMonicWordMultiplication (reducedWordProduct)
open TerminalRowMultiplicity (subst_digitRows)
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicBasis (unit_basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem full_product (q p F R S t A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] scalarVector p F one (monicMul q F R S A B) ≐
      monicMul p F (residueRelation q p F R) t (scalarVector p F one A) (scalarVector p F one B) := by
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hq
  have upper := monic_mul_words q F R S A B hq hF hR
  have lower := monic_mul_words p F _ t (scalarVector p F one A) (scalarVector p F one B)
    hp hF (residue_relation_lt q p F R pos)
  ipra_rw [upper,lower] using [subst_scalarVector]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [pos,big,hd] using [subst_scalarVector,subst_digitRows,
    residueWordVector,subst_monicProductCode,subst_residueRelation,dvd]
  ipra_scope j sh Δ shifting [q,p,F,R,A,B]
  refine (project_at _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (residue_word_vector_at _ _ _ _ hj).eqSymm)
  have read := residue_word_vector_at q' F' (monicProductCode q' F' R' A' B') j hj
  exact (congrAp2 remF read (.eqRefl _)).eqTrans (full_product_digit _ _ _ _ _ _ _ big pos hd hj)

theorem full_hom (q p F R S t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffHom projectBody q F R S p F (residueRelation q p F R) t (pairT p F) := by
  have pos := le_trans Common.one_le_two hp
  have add := (project_linear q F p F pos (le_trans Common.one_le_two hq) hd (le_refl _)).andE₁
  refine .andI add.andE₁ (.andI ?_ (.andI add.andE₂ ?_))
  · refine (project_body _ _ _).eqTrans ?_
    refine (scalar_right_congr _ _ _ (unit_basis q F R S hq hF hR)).eqTrans ?_
    exact (project_basis _ _ _ _ _ hp hq (le_refl _)).eqTrans
      (unit_basis _ _ _ _ hp hF (residue_relation_lt _ _ _ _ pos)).eqSymm
  · ipra_enter with [hp,hq,hd,hF,hR] using [subst_homMul,dvd,subst_residueRelation,pw]
    unfold homMul
    refine (project_body _ _ _).eqTrans ?_
    exact (full_product _ _ _ _ _ _ _ _ hq hp hd hF hR).eqTrans
      (mul_pair_congr _ _ _ _ (project_body _ _ _).eqSymm (project_body _ _ _).eqSymm)

#print axioms full_product
#print axioms full_hom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
