import IPRADerivations.Algebra.FiniteAlgebra.ResidueSums
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicCommutative

/-!
# Scalar factors in the packed residue vector product

The packed scalar action uses the same modulus, width, and tensor
as the determinant and quotient programs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueScalar

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicCommutative (monic_product_vector_comm_of_dimensions)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open TerminalJetResidueProducts (product_coordinate_scale_left scaledCoordinates subst_scaledCoordinates zeroCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A scalar on the left input can be read on the complete product. -/
theorem product_vector_scale_left_of_coordinates (q T D a A S B : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (scaled : Γ ⊢[PRAAx] scaledCoordinates q D a A S) :
    Γ ⊢[PRAAx] productVector q T D S B ≐
      scalarVector q D a (productVector q T D A B) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [live] with [scaled' := scaled] using [subst_scaledCoordinates]
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let a' := Syn.shift a
  let A' := Syn.shift A
  let B' := Syn.shift B
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  let S' := Syn.shift S
  have positive : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have lhs := (product_vector_at q' T' D' S' B' l live).eqTrans
    (product_coordinate_scale_left q' T' D' A' S' B' a' l positive scaled')
  have rhs := (scalar_vector_at q' D' a' (productVector q' T' D' A' B') l live).eqTrans
    (congrAp2 remF (congrMul (.eqRefl a') (product_vector_at q' T' D' A' B' l live)) (.eqRefl q'))
  simpa only [Δ, q', T', D', a', A', B', S', l, Syn.shift, subst_scalarVector, subst_productVector] using
    lhs.eqTrans rhs.eqSymm

/-- A coded scalar on the left input is a scalar on the complete product. -/
theorem product_vector_scale_left (q T D a A B : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] productVector q T D (scalarVector q D a A) B ≐
      scalarVector q D a (productVector q T D A B) :=
  product_vector_scale_left_of_coordinates q T D a A (scalarVector q D a A) B hq (scalar_vector_coordinates q D a A)

export LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_multiply)

/-- A scalar equal to the packet modulus kills all live entries. -/
theorem scalar_vector_modulus_zero (q D A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] zeroCoordinates (scalarVector q D q A) D := by
  ipra_enter [live]
  let q' := Syn.shift q
  let D' := Syn.shift D
  let A' := Syn.shift A
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  have pos := Common.pos_of_one_le ((Order.shift_one_le hq).wk : Δ ⊢[PRAAx] le one q')
  have remZero : Δ ⊢[PRAAx] rem (q' * entry A' l) q' ≐ zero :=
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl q')).eqTrans ((rem_add_mul' pos).eqTrans (rem_zero q'))
  simpa only [Δ, q', D', A', l, Syn.shift, subst_scalarVector] using
    (scalar_vector_at q' D' q' A' l live).eqTrans remZero

/-- The monic tensor also pulls a scalar out of its right input. -/
theorem monic_product_vector_scale_right_of_dimensions (q D F P a A B : PTm k)
    (qEq : Γ ⊢[PRAAx] modulus P ≐ q) (dEq : Γ ⊢[PRAAx] width P ≐ D)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let Q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] productVector Q T d A (scalarVector Q d a B) ≐
      scalarVector Q d a (productVector Q T d A B) := by
  intro C Q d T
  let B₁ := scalarVector Q d a B
  have positive : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl one) qEq.eqSymm hq
  refine (monic_product_vector_comm_of_dimensions q D F P A B₁ qEq dEq hq hD).eqTrans
    ((product_vector_scale_left Q T d a B A positive).eqTrans ?_)
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl Q, .eqRefl d, .eqRefl a, monic_product_vector_comm_of_dimensions q D F P B A qEq dEq hq hD]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueScalar
