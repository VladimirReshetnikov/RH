import IPRADerivations.Algebra.FiniteSeries.PresentedCoefficients
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwist
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueProductUnits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueScalar

/-! Split powers of a local parameter inside the packed monic quotient.
The defining word R need not give an irreducible polynomial. We keep the
power of p as a scalar acting separately on every output coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (MonicPresentation)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector productFold subst_productFold
  product_congr product_fold_zero product_fold_succ fold_length_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_basis)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def monicPacket (q F R S : PTm n) :=
  rawPacketFromTensor q F (monicProductWord q F R) S
ipra_subst monicPacket [subst_rawPacketFromTensor,subst_monicProductWord]

/-- Keep the exact raw packet used in the determinant and take its
coefficient laws from the general monic presentation. -/
def rawPresentation : MonicPresentation where
  packet := @monicPacket
  subst_packet := @subst_monicPacket
  dimensions := by
    intro n Γ q d R S
    have e := raw_packet_tensor_unit_fields (Γ := Γ) q d (monicProductWord q d R) S
    exact .andI e.andE₁ e.andE₂.andE₁
  unit_basis := @monic_residue_unit_basis

def monicMul (q F R S A B : PTm n) :=
  let P := monicPacket q F R S
  productVector (modulus P) (productTable P (monicProductWord q F R)) (width P) A B
ipra_subst monicMul [subst_monicPacket,subst_productVector,subst_productTable,subst_monicProductWord]

def monicPower (q F R S X k : PTm n) :=
  let P := monicPacket q F R S
  productFold (var 1) (modulus P) (productTable P (monicProductWord q F R)) (width P) (unit P) k X
ipra_subst monicPower [subst_monicPacket,subst_productFold,subst_productTable,subst_monicProductWord,subst_unit]

theorem monic_power_zero (q F R S X : PTm n) :
    Γ ⊢[PRAAx] monicPower q F R S X zero ≐ unit (monicPacket q F R S) :=
  product_fold_zero (var 1) _ _ _ _ X

theorem monic_power_succ (q F R S X i : PTm n) :
    Γ ⊢[PRAAx] monicPower q F R S X (succ i) ≐ monicMul q F R S (monicPower q F R S X i) X :=
  product_fold_succ (var 1) _ _ _ _ i X

theorem monic_power_unit (q F R S X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicMul q F R S (unit (monicPacket q F R S)) (monicPower q F R S X i) ≐
      monicPower q F R S X i := by
  let _ := rawPresentation.coefficients
  exact coeff_power_unit q F R S X i hq hF hR

theorem monic_power_add (q F R S X i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicPower q F R S X (i+j) ≐
      monicMul q F R S (monicPower q F R S X i) (monicPower q F R S X j) := by
  let _ := rawPresentation.coefficients
  exact coeff_power_add q F R S X i j hq hF hR

theorem monic_scalar_left (q F R S c A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] monicMul q F R S (scalarVector q F c A) B ≐
      scalarVector q F c (monicMul q F R S A B) :=
  rawPresentation.scalar_left q F R S c A B hq

theorem monic_scalar_right (q F R S c A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] monicMul q F R S A (scalarVector q F c B) ≐
      scalarVector q F c (monicMul q F R S A B) :=
  rawPresentation.scalar_right q F R S c A B hq hF

/-- Iterate the defining relation at multiples of its degree. -/
theorem monic_power_blocks (q F R S p D X U k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] monicPower q F R S X (D*k) ≐ scalarVector q F (pw p k) (monicPower q F R S U k) := by
  let _ := rawPresentation.coefficients
  exact (coeff_power_mul q F R S X D k hq hF hR).eqTrans
    ((coeff_power_congr q F R S root (.eqRefl k)).eqTrans
      (coeff_power_scaled q F R S p U k hq hF hR))

/-- Twisting splits the numerator into a scalar p-power and the product
of the corresponding power of U with the residual power of X. -/
theorem twist_power (q F R S p D d L X U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] monicPower q F R S X D ≐ scalarVector q F p U) :
    Γ ⊢[PRAAx] monicMul q F R S (monicPower q F R S X (twistHeight D))
        (monicPower q F R S X (rootHeight p D d L)) ≐
      scalarVector q F (pw p (rootOrder p D d L)) (monicMul q F R S
        (monicPower q F R S U (rootOrder p D d L)) (monicPower q F R S X (tailHeight p D d L))) := by
  refine (monic_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (fold_length_congr (var 1) _ _ _ _ X (twist_split p D d L hD)).eqTrans ?_
  refine (monic_power_add q F R S X _ _ hq hF hR).eqTrans ?_
  exact (product_congr _ _ _ (monic_power_blocks q F R S p D X U _ hq hF hR root) (.eqRefl _)).eqTrans
    (monic_scalar_left q F R S _ _ _ (le_trans Common.one_le_two hq))

#print axioms rawPresentation
#print axioms monic_power_zero
#print axioms monic_power_succ
#print axioms monic_power_unit
#print axioms monic_power_add
#print axioms monic_scalar_left
#print axioms monic_scalar_right
#print axioms monic_power_blocks
#print axioms twist_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
