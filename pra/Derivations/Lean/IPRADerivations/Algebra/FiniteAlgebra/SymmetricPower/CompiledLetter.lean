import IPRADerivations.Algebra.FiniteAlgebra.SymmetricPower.SymmetricPowerFromExponents
import IPRADerivations.Combinatorics.Multinomial.ExponentReading

/-!
# Compile a product of symmetric-power coefficients

At each original letter, read the two exponent blocks and compute
their symmetric-power coefficient from the raw matrix. The full
letter entry is the residue product of these literal coefficients.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledLetter

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra
  (readResidueVector read_residue_vector_of_value_eq productFold subst_productFold product_fold_reads_prod)
open HeckeColengthExponentWords (letterCount variableCount degree)
export HeckeColengthExponentWords (letterExponentRow subst_letterExponentRow letter_exponent_row_at)
export HeckeColengthExponentReading (read_letter_exponent_row)
open HeckeColengthExponentReading (HomogeneousExponents packedExponentWord)
open HeckeColengthSymmetricPowerFromExponents
  (symmetricPowerFromExponents subst_symmetricPowerFromExponents symmetric_power_from_exponents_reads_coeff)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def factorData (P C Q M A B : PTm k) : PTm k :=
  pairT (pairT P C) (pairT (pairT Q M) (pairT A B))

ipra_subst factorData [subst_pairT]

private def factorTerm (P C Q M A B s : PTm k) : PTm k :=
  symmetricPowerFromExponents P C (entry M s) (variableCount Q) (degree Q)
    (letterExponentRow Q A s) (letterExponentRow Q B s)

ipra_subst factorTerm [subst_symmetricPowerFromExponents, subst_letterExponentRow, subst_entry, subst_fstT, subst_sndT]

private def factorBody : PTm 2 :=
  factorTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private theorem factor_body_at (P C Q M A B s : PTm k) :
    Γ ⊢[PRAAx] inst2 factorBody s (factorData P C Q M A B) ≐ factorTerm P C Q M A B s := by
  ipra_eval [factorBody, factorData, subst_factorTerm]

/-- Compute a full letter entry using only the raw letter matrices
and the original pair of monomial words. -/
def compiledLetterEntry (P C Q M A B : PTm k) : PTm k :=
  productFold factorBody (modulus P) (productTable P C) (width P)
    (residueWordVector (modulus P) (width P) (unitWord P)) (letterCount Q) (factorData P C Q M A B)

ipra_subst compiledLetterEntry [subst_productFold, subst_productTable, residueWordVector, subst_digitRows,
  subst_factorData, subst_fstT, subst_sndT]

/-- The source coefficient index for one letter, as a polynomial exponent. -/
noncomputable def letterIndex {N d n : ℕ} (A : HomogeneousExponents N d n) (s : Fin N) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (A.val s)

@[simp] theorem letterIndex_apply {N d n : ℕ} (A : HomogeneousExponents N d n) (s : Fin N) (b : Fin d) :
    letterIndex A s b = A.val s b := by simp [letterIndex]

/-- The literal computed residue product reads the same original
letter representation coefficient from the raw projected letter
matrices, with both exponent blocks read from their original words. -/
theorem compiled_letter_entry_reads_prod {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C Q M A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue (variableCount Q) e)
    (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (α β : HomogeneousExponents (termValue (letterCount Q) e) (termValue (variableCount Q) e)
      (termValue (degree Q) e))
    (hAlpha : termValue A e = packedExponentWord α) (hBeta : termValue B e = packedExponentWord β)
    (matrix : Fin (termValue (letterCount Q) e) → Fin (termValue (variableCount Q) e) →
      Fin (termValue (variableCount Q) e) → K)
    (hMatrix : ∀ s r c,
      readResidueVector φ (cell (entry M (num s.val)) (num r.val) (num c.val)) (width P) basis = matrix s r c) :
    readResidueVector φ (compiledLetterEntry P C Q M A B) (width P) basis =
      ∏ s : Fin (termValue (letterCount Q) e),
        (∏ c : Fin (termValue (variableCount Q) e),
          (∑ r : Fin (termValue (variableCount Q) e),
            MvPolynomial.C (matrix s r c) * MvPolynomial.X r)^β.val s c).coeff (letterIndex α s) := by
  unfold compiledLetterEntry
  rw [product_fold_reads_prod φ _ _ _ _ _ _ hq basis hTable hUnit, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [read_residue_vector_of_value_eq φ (width P) basis
    (StandardArithmetic.eval_eq e (factor_body_at P C Q M A B (num s.val))), factorTerm]
  simpa only [letterIndex_apply] using
    symmetric_power_from_exponents_reads_coeff φ C (entry M (num s.val)) (variableCount Q) (degree Q)
      (letterExponentRow Q A (num s.val)) (letterExponentRow Q B (num s.val)) hq hd basis hTable hUnit
      (matrix s) (letterIndex α s) (letterIndex β s) (hMatrix s)
      (by simpa only [letterIndex_apply] using read_letter_exponent_row Q A e α hAlpha s)
      (by simpa only [letterIndex_apply] using read_letter_exponent_row Q B e β hBeta s)
      (by simpa only [letterIndex_apply] using β.prop s)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCompiledLetter
