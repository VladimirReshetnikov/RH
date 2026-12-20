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
open Primes (prime)
open HeckeColengthResidueSums (weightedVector subst_weightedVector)
open GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open GaussianScalarDeterminant (factorBody factorData)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueDeterminant (termsData subst_termsData signBody productBody
  sign_body_at product_body_at signTerm subst_signTerm)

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

theorem word_product_at (p F S H A m u : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody u (data p F S H A m) ≐
      liftedProduct factorBody p F S H m (factorData A m (wordCode m u)) :=
  let P := liftPacket p F S H
  product_body_at (modulus P) (productTable P (liftTensor p F H)) (width P) (unit P) A m u

theorem word_sign_at (p F S H A m u : PTm n) :
    Γ ⊢[PRAAx] inst2 signBody u (data p F S H A m) ≐ signTerm (pw p (succ H)) m u := by
  let P := liftPacket p F S H
  refine (sign_body_at (modulus P) (productTable P (liftTensor p F H)) (width P) (unit P) A m u).eqTrans ?_
  ipra_rw [(lift_fields (Γ := Γ) p F S H).andE₁] using [subst_signTerm]

theorem signed_word (p F S H z d A B m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (room : Γ ⊢[PRAAx] lt (m*d) F)
    (h : Γ ⊢[PRAAx] cells p F H z d A B m) :
    let x := data p F S H A m
    let R := inst2 productBody u x
    Γ ⊢[PRAAx] low F R (m*d) ⋏ qAgrees p (succ H)
      (visibleNat (inst2 signBody u x * value F R z)) (inst2 GaussianScalarDeterminant.signedBody u (pairT B m)) := by
  dsimp only
  have prod := realize_word p F S H z d A B m (wordCode m u) hp room h
  ipra_rw [word_product_at,word_sign_at] using [subst_low,subst_value,subst_visibleNat,subst_qAgrees]
  exact .andI prod.andE₁ (q_agree_congr (.eqRefl _) (GaussianScalarDeterminant.signed_body_at B m u).eqSymm
    (RationalPrimeDivisibility.q_agree_natural_mul hp (sign_agrees p H m u hp) prod.andE₂))

#print axioms word_product_at
#print axioms word_sign_at
#print axioms det_as_sum
#print axioms signed_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
