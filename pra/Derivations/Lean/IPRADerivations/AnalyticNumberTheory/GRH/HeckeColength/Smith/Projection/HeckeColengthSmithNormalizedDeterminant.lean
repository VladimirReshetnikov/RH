import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedDiagonal
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffixInverse

/-! The normalized projection of the original emitted basis has an
explicit determinant inverse. Both determinant and inverse consume the
same original row and column addresses. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueDiagonalInverse (residueDiagonalInverse subst_residueDiagonalInverse)
open HeckeColengthResidueInverseSearch (residueInverse residue_inverse_of_product)
open HeckeColengthResidueSuffixInverse (residueSuffixDeterminant subst_residueSuffixDeterminant
  monic_residue_suffix_inverse_zero monic_residue_suffix_inverse_succ residue_suffix_full_determinant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit subst_smithCanonicalBit)
open HeckeColengthSmithElimination (smithState subst_smithState)
open HeckeColengthSmithEliminationDeterminant
  (smithDeterminantPaid subst_smithDeterminantPaid smithStateDeterminant subst_smithStateDeterminant)
open HeckeColengthSmithNormalizedDiagonal (monic_smith_paid_normalized_diagonal_unit)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection subst_smithNormalizedProjection)
open HeckeColengthSmithNormalizedSuffix (monic_smith_paid_normalized_suffix_clear)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The determinant of the trailing square selected by the original
backward height is inverted by the literal bounded diagonal program. -/
theorem monic_smith_paid_normalized_suffix_inverse (p D S A n U H W t : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (bound : Γ ⊢[PRAAx] le t n) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let N := smithNormalizedProjection P C p (succ H) A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] productVector Q (productTable P C) d
      (residueSuffixDeterminant P C N (monus n t) t) (residueDiagonalInverse P C N n t) ≐ unitVector P) := by
  intro q F C P Q d N canon paid
  ipra_qfind_upto t with
    (productVector (Syn.shift Q) (Syn.shift (productTable P C)) (Syn.shift d)
      (residueSuffixDeterminant (Syn.shift P) (Syn.shift C) (Syn.shift N) (monus (Syn.shift n) (var 0)) (var 0))
      (residueDiagonalInverse (Syn.shift P) (Syn.shift C) (Syn.shift N) (Syn.shift n) (var 0)) ≐
      Syn.shift (unitVector P))
  · have hq : Γ ⊢[PRAAx] le two q := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le H)))
    exact monic_residue_suffix_inverse_zero q D F S N n hq hD
      (lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq))
  · ipra_step [hI, hlt] with [hpc, hD, found, bound, canon, paid]
      using [q, F, C, P, Q, d, N, modulus, width, unitVector, unitWord, residueWordVector,
        subst_digitRows, HeckeColengthPackedProducts.subst_productTable]
    have hq := le_trans (prime_of_test hpc).andE₁ (le_base_pw (Order.lt_succ_of_le (zero_le (Syn.subst (var ∘ Fin.succ) H))))
    have live := lt_of_lt_of_le hlt bound
    exact monic_residue_suffix_inverse_succ _ _ _ _ _ _ (var 0) hq hD
      (lift_monic_word_lt _ _ _ (firstMonicIrreducibleWord _ _) (le_trans le_one_two hq)) live
      (monic_smith_paid_normalized_suffix_clear _ _ _ _ _ _ _ _ (monus _ (succ (var 0))) (var 0) hpc hD found
        (le_congr ((eq_add_of_le live).eqTrans (add_comm _ _)) (.eqRefl _) (le_refl _)) canon paid)
      (residue_inverse_of_product _ _ _ _ (raw_packet_modulus_positive _ _ _ _ (le_trans le_one_two hq))
        (monic_smith_paid_normalized_diagonal_unit _ _ _ _ _ _ _ _ (monus _ (succ (var 0))) hpc hD found
          (Common.monus_succ_lt _ _ live) canon paid))
      hI

/-- The actual normalized Smith projection has an invertible residue
determinant at the original packet precision. -/
theorem monic_smith_paid_normalized_determinant_inverse (p D S A n U H W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let N := smithNormalizedProjection P C p (succ H) A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] productVector Q T d
      (residueDeterminant Q T d (unitVector P) N n) (residueDiagonalInverse P C N n n) ≐ unitVector P) := by
  intro q F C P Q d T N canon paid
  have suffix := monic_smith_paid_normalized_suffix_inverse p D S A n U H W n hpc hD found (le_refl n) canon paid
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le one q := le_trans (le_trans le_one_two hp) (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have pos := raw_packet_modulus_positive q D C S hq
  have shift : Γ ⊢[PRAAx] residueSuffixDeterminant P C N (monus n n) n ≐ residueSuffixDeterminant P C N zero n := by
    ipra_congr (residueSuffixDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl P, .eqRefl C, .eqRefl N, monus_self n, .eqRefl n]
  have exactDet := shift.eqTrans (residue_suffix_full_determinant P C N n pos)
  refine (?_ : Γ ⊢[PRAAx] productVector Q T d (residueDeterminant Q T d (unitVector P) N n)
        (residueDiagonalInverse P C N n n) ≐
      productVector Q T d (residueSuffixDeterminant P C N (monus n n) n) (residueDiagonalInverse P C N n n)).eqTrans suffix
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, exactDet.eqSymm, .eqRefl (residueDiagonalInverse P C N n n)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDeterminant
