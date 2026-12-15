import IPRADerivations.Algebra.PolynomialWords.MonicProjectionProduct
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicResidueReadback
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicResidueRepack

/-! # Project the packed monic multiplication to a smaller quotient

Taking the first I entries modulo p is multiplication preserving if
the monic relation vanishes modulo (p, X^I). Both inputs may be
arbitrary vector codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicResidueReadback (monic_residue_word_product)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector pack_residue_vector_at
  pack_residue_vector_lt product_vector_congr_residues decoded_pack_equal_residues)
open HeckeColengthMonicWordMultiplication (reducedWordProduct)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)
open MonicProjection (lowZero subst_lowZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monicProductCode (q D R A B : PTm n) :=
  reducedWordProduct q (D+D) D R (packResidueVector q D A) (packResidueVector q D B)
theorem subst_monicProductCode {m : ℕ} (σ : Fin n → PTm m) (q D R A B : PTm n) :
    Syn.subst σ (monicProductCode q D R A B) =
      monicProductCode (Syn.subst σ q) (Syn.subst σ D) (Syn.subst σ R) (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [monicProductCode,reducedWordProduct,subst_rmod,pmul,subst_four,subst_packResidueVector,PTm.subst_add]

theorem monic_packet_product (P R A B : PTm n) (hq : Γ ⊢[PRAAx] le two (modulus P))
    (hD : Γ ⊢[PRAAx] le one (width P)) (hR : Γ ⊢[PRAAx] lt R (pw (modulus P) (width P))) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D R)
    Γ ⊢[PRAAx] productVector q T D A B ≐
      residueWordVector q D (monicProductCode q D R A B) := by
  intro q D T
  let W := packResidueVector q D
  have pos := le_trans Common.one_le_two hq
  refine (product_vector_congr_residues q T D A B _ _ pos
    (decoded_pack_equal_residues _ _ _ pos) (decoded_pack_equal_residues _ _ _ pos)).eqTrans ?_
  exact monic_residue_word_product P (D+D) R (W A) (W B) hq hD hR (le_refl _)
    (pack_residue_vector_lt _ _ _ pos) (pack_residue_vector_lt _ _ _ pos)

/-- Read the product of arbitrary vectors by packing the two inputs separately. -/
theorem monic_product_of_dimensions (q D R P A B : PTm n)
    (eq : Γ ⊢[PRAAx] modulus P ≐ q) (ed : Γ ⊢[PRAAx] width P ≐ D)
    (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] productVector q (productTable P (monicProductWord q D R)) D A B ≐ residueWordVector q D (monicProductCode q D R A B) := by
  have e := monic_packet_product P R A B (le_congr (.eqRefl _) eq.eqSymm hq)
    (le_congr (.eqRefl _) ed.eqSymm hD) (lt_congr (.eqRefl _) (congrAp2 powF ed eq).eqSymm hR)
  dsimp only at e
  ipra_rw [eq,ed] at e using [subst_productVector,subst_productTable,subst_monicProductWord,
    residueWordVector,subst_digitRows,subst_monicProductCode]
  exact e

#print axioms monic_product_of_dimensions

open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement)

theorem pack_project (p Q D I A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D) :
    let X := packResidueVector Q D A
    let Y := packResidueVector p I (scalarVector p I one A)
    Γ ⊢[PRAAx] primeWordAgreement Q p I X Y := by
  dsimp only
  unfold primeWordAgreement
  ipra_enter [hj] with [hp,hQ,hdiv,hD] using [subst_packResidueVector,subst_scalarVector,dvd]
  ipra_scope j sh Δ shifting [p,Q,D,I,A]
  have pos := Common.pos_of_one_le hp
  have raw := pack_residue_vector_at Q' D' A' j hQ (lt_of_lt_of_le hj hD)
  have act := (scalar_vector_at p' I' one A' j hj).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))
  have out := pack_residue_vector_at p' I' (scalarVector p' I' one A') j hp hj
  refine (congrAp2 remF raw (.eqRefl p')).eqTrans ?_
  exact (Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv)).eqTrans
    ((rem_eq_of_eq_rem pos act).eqSymm.eqTrans out.eqSymm)

theorem project_monic_words (p Q D I R A B : PTm n)
    (pos : Γ ⊢[PRAAx] le one p) (big : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D)
    (vanish : Γ ⊢[PRAAx] lowZero p Q I R) :
    Γ ⊢[PRAAx] scalarVector p I one (residueWordVector Q D (monicProductCode Q D R A B)) ≐
      residueWordVector p I (monicProductCode p I zero
        (scalarVector p I one A) (scalarVector p I one B)) := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hj] with [pos,big,hdiv,hD,vanish] using [subst_scalarVector,subst_digitRows,
    residueWordVector,subst_monicProductCode,subst_lowZero,dvd]
  ipra_scope j sh Δ shifting [p,Q,D,I,R,A,B]
  refine (scalar_vector_at _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (residue_word_vector_at _ _ _ _ hj).eqSymm)
  have read := residue_word_vector_at Q' D' (monicProductCode Q' D' R' A' B') j (lt_of_lt_of_le hj hD)
  refine (congrAp2 remF ((one_mul _).eqTrans read) (.eqRefl p')).eqTrans ?_
  exact MonicProjection.product_at p' Q' D' I' R' _ _ _ _ j pos big hdiv hD vanish
    (pack_project p' Q' D' I' A' pos big hdiv hD) (pack_project p' Q' D' I' B' pos big hdiv hD) hj

#print axioms subst_monicProductCode
#print axioms monic_packet_product
#print axioms pack_project
#print axioms project_monic_words

end LeanProofs.IPRA.Algebra.FiniteAlgebra
