import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision

/-! Obtain the coordinate comparison from a scalar multiple of the unit before twisting. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector scalarVector subst_scalarVector)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (scalar_vector_at)
open private scalar_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A scalar coefficient equality in the residue algebra before
twisting. The only integral target required here is p^(2d) G. -/
def localEquality (p d F R S y W : PTm n) :=
  let q := pw p (d+d)
  let c := multiply (natCode q) y
  integral p c ⋏ W ≐ scalarVector q F (scalarResidue p (d+d) c) (unit (monicPacket q F R S))

theorem twist_target (p d F R S X k l y W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (hl : Γ ⊢[PRAAx] lt l F) (e : Γ ⊢[PRAAx] localEquality p d F R S y W) :
    let q := pw p (d+d)
    let T := monicPower q F R S X k
    let c := multiply (natCode (pw p d)) y
    Γ ⊢[PRAAx] agreesAt p (d+d)
      (multiply (natCode (pw p d)) (multiply c (natCode (entry T l))))
      (natCode (entry (monicMul q F R S T W) l)) := by
  intro q T c
  have pos := le_trans Common.one_le_two hq
  have u := (monic_raw_product_vector_comm q F R S T (unit (monicPacket q F R S)) pos hF).eqTrans
    (monic_power_unit q F R S X k hq hF hR)
  have prod := (product_congr _ _ _ (.eqRefl T) e.andE₂).eqTrans
    ((monic_scalar_right q F R S _ _ _ pos hF).eqTrans (scalar_congr _ _ (.eqRefl _) u))
  have read := (entry_congr prod (.eqRefl l)).eqTrans (scalar_vector_at _ _ _ _ _ hl)
  have base := VectorJet.multiply_natural (entry T l) hp (scalar_residue _ (d+d) _ hp e.andE₁)
  refine agree_congr ?_ (natCode_congr read.eqSymm)
    (agree_chain hp base (VectorJet.reverse_agreement hp (agree_remainder _ _ _ hp)))
  refine (multiply_congr ?_ (.eqRefl _)).eqTrans (multiply_associative _ _ _)
  exact (multiply_congr ((natCode_congr (pw_add _ _ _)).eqTrans
    (GaussianRationalSyntheticBounds.natCode_multiply _ _).eqSymm) (.eqRefl _)).eqTrans
      (multiply_associative _ _ _)

#print axioms twist_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
