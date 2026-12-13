import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionSign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionSum

/-! The prescribed lifted determinant reduces compatibly at any common precision that retains the cell data. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminant (wordCode)
open GaussianScalarDeterminant (factorBody factorData)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueDeterminant (signBody productBody product_body_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)

theorem word_product_at (p F S H A m u : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody u (data p F S H A m) ≐
      liftedProduct factorBody p F S H m (factorData A m (wordCode m u)) :=
  let P := liftPacket p F S H
  product_body_at (modulus P) (productTable P (liftTensor p F H)) (width P) (unit P) A m u

theorem stable_det (p k F S H K d A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (room : Γ ⊢[PRAAx] lt (m*d) F) (h : Γ ⊢[PRAAx] stableCells (pw p k) F d A B m) :
    Γ ⊢[PRAAx] stable (pw p k) F (m*d) (liftDet p F S H A m) (liftDet p F S K B m) := by
  ipra_rw [det_as_sum p F S H A m,det_as_sum p F S K B m] using [subst_stable]
  refine stable_sum signBody productBody p k F H K (count m) (m*d)
    (data p F S H A m) (data p F S K B m) hp hkH hkK ?_
  unfold stableTerms
  ipra_enter [_hu] with [hp,hkH,hkK,room,h] using [subst_prime,subst_stableCells,subst_stable,subst_data,subst_count]
  refine .andI ?_ ((lower_sign _ _ _ _ _ _ _ _ hp hkH).eqTrans (lower_sign _ _ _ _ _ _ _ _ hp hkK).eqSymm)
  ipra_rw [word_product_at,word_product_at] using [subst_stable]
  exact stable_word _ _ _ _ _ _ _ _ _ _ _ hp hkH hkK room h

#print axioms word_product_at
#print axioms stable_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
