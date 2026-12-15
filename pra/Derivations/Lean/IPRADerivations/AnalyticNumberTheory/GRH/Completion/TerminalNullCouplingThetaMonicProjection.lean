import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicWordProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicPrimeReduction

/-! # Project the packed monic multiplication to a smaller quotient

Taking the first I entries modulo p is multiplication preserving if
the monic relation vanishes modulo (p, X^I). Both inputs may be
arbitrary vector codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
export LeanProofs.IPRA.Algebra.FiniteAlgebra (monicProductCode subst_monicProductCode)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (monic_packet_product project_monic_words)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)
open MonicProjection (lowZero subst_lowZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the product of arbitrary vectors by packing the two inputs separately. -/
theorem monic_mul_words (q D R S A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] monicMul q D R S A B ≐ residueWordVector q D (monicProductCode q D R A B) := by
  let P := monicPacket q D R S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D (monicProductWord q D R) S
  have eq : Γ ⊢[PRAAx] modulus P ≐ q := fields.andE₁
  have ed : Γ ⊢[PRAAx] width P ≐ D := fields.andE₂.andE₁
  have e := monic_packet_product P R A B (le_congr (.eqRefl _) eq.eqSymm hq)
    (le_congr (.eqRefl _) ed.eqSymm hD) (lt_congr (.eqRefl _) (congrAp2 powF ed eq).eqSymm hR)
  dsimp only at e
  ipra_rw [eq,ed] at e using [subst_productVector,subst_productTable,subst_monicProductWord,
    residueWordVector,subst_digitRows,subst_monicProductCode]
  change _ ⊢[PRAAx] productVector (modulus P) (productTable P (monicProductWord q D R))
    (width P) A B ≐ _
  ipra_rw [eq,ed] using [subst_productVector]
  exact e

theorem project_monic_mul (p Q D I R S S' A B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hQ : Γ ⊢[PRAAx] le two Q) (hdiv : Γ ⊢[PRAAx] dvd p Q) (hi : Γ ⊢[PRAAx] le one I)
    (hD : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (vanish : Γ ⊢[PRAAx] lowZero p Q I R) :
    Γ ⊢[PRAAx] scalarVector p I one (monicMul Q D R S A B) ≐
      monicMul p I zero S' (scalarVector p I one A) (scalarVector p I one B) := by
  have pos := le_trans Common.one_le_two hp
  have big := le_trans Common.one_le_two hQ
  have upper := monic_mul_words Q D R S A B hQ (le_trans hi hD) hR
  have lower := monic_mul_words p I zero S' (scalarVector p I one A) (scalarVector p I one B)
    hp hi (pw_one_le pos I)
  ipra_rw [upper,lower] using [subst_scalarVector]
  exact project_monic_words p Q D I R A B pos big hdiv hD vanish

#print axioms monic_mul_words
#print axioms project_monic_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
