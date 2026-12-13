import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSign

/-! Include the sign stored with a residue determinant and convert one summand
to the corresponding Gaussian signed product. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod product_zero product_succ subst_qprod)
open GaussianRationalFiniteSum (sum subst_sum)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound count subst_count)
open GaussianScalarDeterminant (factorBody factorData subst_factorData factor_body_at rawProduct
  subst_rawProduct signedBody signedTerm signed_body_at scalarDet scalar_leibniz)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueDeterminant (termsData subst_termsData signBody productBody
  sign_body_at product_body_at signTerm subst_signTerm productTerm subst_productTerm residueDeterminant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p F S H A m : PTm n) :=
  let P := liftPacket p F S H
  termsData (modulus P) (productTable P (liftTensor p F H)) (width P) (unit P) A m
ipra_subst data [modulus,width,subst_liftPacket,subst_liftTensor,subst_productTable,subst_unit]

theorem det_as_sum (p F S H A m : PTm n) :
    Γ ⊢[PRAAx] liftDet p F S H A m ≐
      weightedVector signBody productBody (pw p (succ H)) F (count m) (data p F S H A m) := by
  have h := lift_fields (Γ := Γ) p F S H
  change Γ ⊢[PRAAx] weightedVector signBody productBody (modulus (liftPacket p F S H))
    (width (liftPacket p F S H)) (count m) (data p F S H A m) ≐ _
  ipra_congr (weightedVector signBody productBody (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h.andE₁,h.andE₂,.eqRefl (count m),.eqRefl (data p F S H A m)] using [subst_weightedVector]

theorem signed_word (p F S H z d A B m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (m*d) F)
    (h : Γ ⊢[PRAAx] cells p F H z d A B m) :
    let x := data p F S H A m
    let R := inst2 productBody u x
    Γ ⊢[PRAAx] low F R (m*d) ⋏ qAgrees p (succ H)
      (visibleNat (inst2 signBody u x * value F R z)) (inst2 GaussianScalarDeterminant.signedBody u (pairT B m)) := by
  intro x R
  let P := liftPacket p F S H
  let T := productTable P (liftTensor p F H)
  have e : Γ ⊢[PRAAx] R ≐ liftedProduct factorBody p F S H m (factorData A m (wordCode m u)) :=
    product_body_at (modulus P) T (width P) (unit P) A m u
  have sign := sign_body_at (Γ := Γ) (modulus P) T (width P) (unit P) A m u
  have eq : Γ ⊢[PRAAx] inst2 signBody u x ≐ signTerm (pw p (succ H)) m u := by
    refine sign.eqTrans ?_
    ipra_rw [(lift_fields (Γ := Γ) p F S H).andE₁] using [subst_signTerm]
  have prod := realize_word p F S H z d A B m (wordCode m u) hp room h
  ipra_rw [e,eq] using [subst_low,subst_value,subst_visibleNat,subst_qAgrees]
  exact .andI prod.andE₁ (q_agree_congr (visible_mul _ _).eqSymm (GaussianScalarDeterminant.signed_body_at B m u).eqSymm
    (q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp)
      (sign_agrees p H m u hp) prod.andE₂))

#print axioms det_as_sum
#print axioms signed_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
