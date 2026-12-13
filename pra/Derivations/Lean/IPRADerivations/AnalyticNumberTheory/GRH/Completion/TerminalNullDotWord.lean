import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDotRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPackSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobeniusCancel

/-! At the precision-one packet, a dot product is the finite sum of field products. This holds for arbitrary encoded matrices, including unreduced entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthCarryCoefficientSum (dotBody dotData dot_body_at carryDotSum)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProductDims subst_residueMatrixProductDims residue_matrix_product_dims_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_at)
open Primes (prime)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open WordField (plus subst_plus conjugate subst_conjugate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fieldCell (p D A i j : PTm n) := packResidueVector p D (cell A i j)
ipra_subst fieldCell [subst_packResidueVector,subst_cell]

def fieldDot (p D S A B k i j : PTm n) :=
  packResidueVector p D (rowDot (packet p D S) (tensor p D) A B k i j)
ipra_subst fieldDot [subst_packResidueVector,subst_rowDot,subst_packet,subst_tensor]

def times (p D x y : PTm n) := WordField.mul p D (firstMonicIrreducibleWord p D) x y
ipra_subst times [WordField.subst_mul,subst_firstMonicIrreducibleWord]

theorem same_width {p D : PTm n} (S X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (same : Γ ⊢[PRAAx] agrees (width (packet p D S)) X Y) :
    Γ ⊢[PRAAx] packResidueVector p D X ≐ packResidueVector p D Y := by
  have f := (packet_fields (Γ := Γ) p D S).andE₂
  ipra_rw [f] at same using [subst_agrees]
  exact pack_same p D X Y (le_trans Common.one_le_two hp.andE₁) same

theorem zero_width {p D : PTm n} (S X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (z : Γ ⊢[PRAAx] zeroCoordinates X (width (packet p D S))) :
    Γ ⊢[PRAAx] packResidueVector p D X ≐ zero := by
  have f := (packet_fields (Γ := Γ) p D S).andE₂
  ipra_rw [f] at z using [TerminalJetResidueProducts.subst_zeroCoordinates]
  exact pack_zero_of_coordinates p D X (le_trans Common.one_le_two hp.andE₁) z

theorem field_dot_zero (p D S A B i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] fieldDot p D S A B zero i j ≐ zero :=
  zero_width S _ hp (dot_zero _ _ _ _ _ _)

theorem field_dot_next (p D S A B k i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] fieldDot p D S A B (succ k) i j ≐
      plus p D (fieldDot p D S A B k i j) (times p D (fieldCell p D A i k) (fieldCell p D B k j)) := by
  let P := packet p D S
  let C := tensor p D
  let X := rowDot P C A B k i j
  let Y := factor P C A B i j k
  have step : Γ ⊢[PRAAx] agrees (width P) (rowDot P C A B (succ k) i j)
      (sumVector (modulus P) (width P) X Y) := by
    dsimp only [P,C,X,Y]
    unfold agrees
    ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_rowDot,subst_packet,subst_tensor,
      subst_factor,subst_sumVector,modulus,width]
    ipra_scope l sh Δ shifting [p,D,S,A,B,k,i,j]
    exact dot_next _ _ A' B' k' i' j' l (positive D' S' hp) hl
  refine (same_width S _ _ hp step).eqTrans ((pack_sum p D S X Y hp hD).eqTrans ?_)
  have e := pack_product p D S (cell A i k) (cell B k j) hp hD
  ipra_rw [e] using [subst_plus]

#print axioms same_width
#print axioms zero_width
#print axioms field_dot_zero
#print axioms field_dot_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
