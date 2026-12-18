import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianIdentityRemainder
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialGram
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalPolynomialDeterminantTermsGaussianEmbedding

/-! # Rectangular polynomial duals over a monic quotient

The transpose of the first table acts as a left inverse of the
second modulo the defining polynomial. A single residual budget
works for every approximate root in the disk. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDual

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianIdentityRemainder (identityMod residualCost matrix_distance)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDeterminant (evaluatedTable)
open GaussianScalarIdentityDeterminant (identityTable)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable subst_embeddedTable embedded_shape)
open RationalPolynomialGram (gram subst_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m P Q d b k R D z : PTm n}

def product (P Q d b k : PTm n) := embeddedTable (gram P Q d b k) k (d+d)

def dual (F m P Q d b k : PTm n) := identityMod F m (product P Q d b k) k (d+d)

def demand (F m P Q d b k R D : PTm n) :=
  succ (residualCost F m (product P Q d b k) k (d+d) R)*D

ipra_subst product [subst_gram,subst_embeddedTable]
ipra_subst dual [GaussianIdentityRemainder.subst_identityMod,subst_product]
ipra_subst demand [GaussianIdentityRemainder.subst_residualCost,subst_product]

theorem demand_positive (F m P Q d b k R : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (demand F m P Q d b k R D) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) hd

theorem approximate (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (test : Γ ⊢[PRAAx] dual F m P Q d b k)
    (rad : Γ ⊢[PRAAx] bounded z R one) (hd : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] bounded (evaluate F z) one (demand F m P Q d b k R D)) :
    Γ ⊢[PRAAx] entryDistances (evaluatedTable (product P Q d b k) k z) (identityTable k) k one D :=
  matrix_distance hm len lead (embedded_shape _ _ _) test rad hd root

#print axioms approximate
#print axioms demand_positive

end LeanProofs.IPRA.Analysis.RationalPolynomialDual
