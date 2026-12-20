import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorProducts
import IPRADerivations.Foundations.RuntimePermutationInsertionParity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueSigns

/-!
# The cofactor sign of each actual retained residue term

The original inserted word changes the inversion parity by the
last row plus the assigned column. The corresponding two signs
multiply modulo the same residue precision.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorSign

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowGrouping (grouped_word)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking (unpackRank)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count parity parity_cases)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertionParity (inserted_parity_plus_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (productTerm signedResidueTerm)
open HeckeColengthResidueMinorProducts (monic_residue_last_row_product)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

export LeanProofs.IPRA.AnalyticNumberTheory.ResidueSigns
  (residueSignBit subst_residueSignBit residue_sign_bit_congr residue_sign_add_bits residue_sign_nested)

/-- The actual grouped retained word has the smaller word's parity
plus the ordinary last-row cofactor parity. -/
theorem residue_grouped_word_parity (m p r : PTm k)
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    Γ ⊢[PRAAx] parity (succ m) (wordCode (succ m) (unpackRank m (count m*p+r))) ≐
      par (parity m (wordCode m r)+par (m+p)) := by
  let d := wordCode m r
  have w : Γ ⊢[PRAAx] wordCode (succ m) (unpackRank m (count m*p+r)) ≐
      Foundations.RuntimePermutationInsertion.insertedWord m p d := grouped_word m p r hp hr
  have e : Γ ⊢[PRAAx] parity (succ m) (wordCode (succ m) (unpackRank m (count m*p+r))) ≐
      parity (succ m) (Foundations.RuntimePermutationInsertion.insertedWord m p d) := by
    ipra_congr (parity (var 0) (var 1) : PTm 2) with [.eqRefl (succ m), w]
  exact e.eqTrans (inserted_parity_plus_add m p d hp)

/-- The actual surviving signed term reads the genuine cofactor
sign and the pivot times the smaller residue product. -/
theorem monic_residue_minor_signed_term (q D F S U A m p r l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let M := productTerm q₀ T D₀ U (minorTable A m p) m r
    Γ ⊢[PRAAx] rem (signedResidueTerm q₀ T D₀ U A (succ m) (unpackRank m (count m*p+r)) l) q₀ ≐
      rem (residueSignBit q₀ (par (m+p)) * residueSignBit q₀ (parity m (wordCode m r)) *
        entry (productVector q₀ T D₀ (cell A m p) M) l) q₀ := by
  intro C P q₀ T D₀ M
  let h := par (m+p)
  let b := parity m (wordCode m r)
  let t := unpackRank m (count m*p+r)
  let s := residueSignBit q₀ (parity (succ m) (wordCode (succ m) t))
  have positive : Γ ⊢[PRAAx] le one q₀ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have parityEq := residue_grouped_word_parity m p r hp hr
  have signEq : Γ ⊢[PRAAx] rem s q₀ ≐ rem (residueSignBit q₀ b * residueSignBit q₀ h) q₀ :=
    (congrAp2 remF (residue_sign_bit_congr q₀ parityEq) (.eqRefl q₀)).eqTrans
      (residue_sign_add_bits q₀ b h positive (parity_cases m (wordCode m r)) (par_cases (m+p)))
  have product := monic_residue_last_row_product q D F S U A m p r hq hD hF hp hr
  have value := congrAp2 remF (entry_congr product (.eqRefl l)) (.eqRefl q₀)
  exact (rem_mul_congr (Common.pos_of_one_le positive) signEq value).eqTrans
    (congrAp2 remF (congrMul (mul_comm _ _) (.eqRefl _)) (.eqRefl q₀))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorSign
