import IPRADerivations.Algebra.FiniteAlgebra.Monic.PacketUnit
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold

/-! # Packet presentations of a monic algebra

Only the modulus, the width and the constant vector are used.
The other packet fields can encode an auxiliary matrix or be zero.
The theorem statements below also cover unreduced input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width residuePacket subst_residuePacket)
open HeckeColengthPackedProducts (productTable product_table_dimensions)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector product_vector_add_left product_vector_add_right)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold)
open HeckeColengthResidueScalar (product_vector_scale_left monic_product_vector_scale_right_of_dimensions)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open MonicBasis (basis)
open private multiply_packed_zero from IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold

structure MonicPresentation where
  packet {n : ℕ} (q d R S : PTm n) : PTm n
  subst_packet {n m : ℕ} (σ : Fin n → PTm m) (q d R S : PTm n) :
    Syn.subst σ (packet q d R S) =
      packet (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ R) (Syn.subst σ S)
  dimensions {n : ℕ} {Γ : List (Fm PTm n)} (q d R S : PTm n) :
    Γ ⊢[PRAAx] modulus (packet q d R S) ≐ q ⋏ width (packet q d R S) ≐ d
  unit_basis {n : ℕ} {Γ : List (Fm PTm n)} (q d R S : PTm n)
      (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] unitVector (packet q d R S) ≐ basis q d zero

namespace MonicPresentation

/-- A direct presentation stores the constant word 1. The tensor
is generated separately from R, so neither matrix field is needed. -/
def standard : MonicPresentation where
  packet q d _ _ := residuePacket q d zero zero one
  subst_packet σ q d _ _ := by simp only [subst_residuePacket,one,PTm.subst_succ,PTm.subst_zero]
  dimensions := by
    intro n Γ q d R S
    have e := MonicBasis.seed_fields (Γ := Γ) q d one
    exact .andI e.andE₁ e.andE₂.andE₁
  unit_basis := by
    intro n Γ q d R S hq hd hR
    have e := MonicBasis.seed_fields (Γ := Γ) q d one
    unfold unitVector basis
    ipra_rw [e.andE₁,e.andE₂.andE₁,e.andE₂.andE₂,pw_zero q] using [residueWordVector,subst_digitRows]

variable (M : MonicPresentation) {n : ℕ} {Γ : List (Fm PTm n)}

def mul (q d R S A B : PTm n) :=
  let P := M.packet q d R S
  productVector (modulus P) (productTable P (monicProductWord q d R)) (width P) A B

def power (q d R S X k : PTm n) :=
  let P := M.packet q d R S
  productFold (var 1) (modulus P) (productTable P (monicProductWord q d R)) (width P) (unitVector P) k X

/-- The tensor ignores the other fields of a packet. This identity
holds even when the supplied relation exceeds the degree bound. -/
theorem mul_eq (N : MonicPresentation) (q d R S T A B : PTm n) :
    Γ ⊢[PRAAx] M.mul q d R S A B ≐ N.mul q d R T A B := by
  have f := M.dimensions (Γ := Γ) q d R S
  have g := N.dimensions (Γ := Γ) q d R T
  have eq := f.andE₁.eqTrans g.andE₁.eqSymm
  have ed := f.andE₂.eqTrans g.andE₂.eqSymm
  dsimp only [mul]
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [eq,product_table_dimensions _ _ (monicProductWord q d R) eq ed,ed,.eqRefl A,.eqRefl B]

/-- The power fold additionally reads the unit. Two valid
presentations give the same seed and the same multiplication table. -/
theorem power_eq (N : MonicPresentation) (q d R S T X k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] M.power q d R S X k ≐ N.power q d R T X k := by
  have f := M.dimensions (Γ := Γ) q d R S
  have g := N.dimensions (Γ := Γ) q d R T
  have eq := f.andE₁.eqTrans g.andE₁.eqSymm
  have ed := f.andE₂.eqTrans g.andE₂.eqSymm
  have unit := (M.unit_basis q d R S hq hd hR).eqTrans (N.unit_basis q d R T hq hd hR).eqSymm
  let body : PTm 2 := var 1
  dsimp only [power]
  ipra_congr (productFold body (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [eq,product_table_dimensions _ _ (monicProductWord q d R) eq ed,ed,unit,.eqRefl k,.eqRefl X]

theorem mul_add (q d R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] M.mul q d R S A (sumVector q d B C) ≐
      sumVector q d (M.mul q d R S A B) (M.mul q d R S A C) := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_sumVector,subst_productVector]
  exact product_vector_add_right _ _ _ _ _ _ hq

theorem add_mul (q d R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] M.mul q d R S (sumVector q d A B) C ≐
      sumVector q d (M.mul q d R S A C) (M.mul q d R S B C) := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_sumVector,subst_productVector]
  exact product_vector_add_left _ _ _ _ _ _ hq

theorem mul_zero (q d R S A : PTm n) :
    Γ ⊢[PRAAx] M.mul q d R S A (digitRows q d zero) ≐ digitRows q d zero := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_productVector]
  exact multiply_packed_zero _ _ _ _

theorem zero_mul (q d R S A : PTm n) :
    Γ ⊢[PRAAx] M.mul q d R S (digitRows q d zero) A ≐ digitRows q d zero := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_productVector]
  exact raw_empty_left _ _ _ _

theorem zero_add_mul (q d R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q d (digitRows q d zero) (M.mul q d R S A B) ≐ M.mul q d R S A B := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_productVector,subst_sumVector]
  exact zero_add_raw_product _ _ _ _ _ hq

theorem scalar_left (q d R S c A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] M.mul q d R S (scalarVector q d c A) B ≐ scalarVector q d c (M.mul q d R S A B) := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_scalarVector,subst_productVector]
  exact product_vector_scale_left _ _ _ _ _ _ hq

theorem scalar_right (q d R S c A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] M.mul q d R S A (scalarVector q d c B) ≐ scalarVector q d c (M.mul q d R S A B) := by
  have f := M.dimensions (Γ := Γ) q d R S
  have e := monic_product_vector_scale_right_of_dimensions q d R _ c A B f.andE₁ f.andE₂ hq hd
  dsimp only at e
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] at e using [subst_scalarVector,subst_productVector]
  ipra_rw [f.andE₁,f.andE₂] using [subst_scalarVector,subst_productVector]
  exact e

theorem read_product (q d R S A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hR : Γ ⊢[PRAAx] lt R (pw q d)) :
    Γ ⊢[PRAAx] M.mul q d R S A B ≐ residueWordVector q d (monicProductCode q d R A B) := by
  have f := M.dimensions (Γ := Γ) q d R S
  dsimp only [mul]
  ipra_rw [f.andE₁,f.andE₂] using [subst_productVector]
  exact monic_product_of_dimensions q d R _ A B f.andE₁ f.andE₂ hq hd hR

#print axioms standard
#print axioms mul_eq
#print axioms power_eq
#print axioms mul_add
#print axioms add_mul
#print axioms mul_zero
#print axioms zero_mul
#print axioms zero_add_mul
#print axioms scalar_left
#print axioms scalar_right
#print axioms read_product

end MonicPresentation
end LeanProofs.IPRA.Algebra.FiniteAlgebra
