import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicUnitQuotient
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedNormalization
import IPRADerivations.Foundations.SequenceEntries

/-! # Reading the original coefficients from normalized scalar rows

Reading the one-entry rows in the Gaussian embedding gives the
same polynomial before and after normalization. In particular a
rational constant divided by one evaluates literally to the
embedding of that constant at every argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScalarRows

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (evaluate_congr)
open RationalGaussianEmbedding (embed embed_congr embed_recode scalarOne)
open RationalMonicConstant (constant)
open RationalMonicQuotient (quotient constant_by_one)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPolynomialBuffersGaussianEmbedding (normalized subst_normalized normalized_at)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_rows (A m : PTm n) :
    Γ ⊢[PRAAx] coefficients A m ≐ scalarRows (rows A m) m := by
  apply sequence_eq_of_entries
  ipra_enter [hi] using [subst_coefficients,subst_rows,subst_scalarRows]
  exact (coefficient_lookup _ _ _ hi).eqTrans (read _ _ _ hi).eqSymm

theorem coefficients_normalized (P m : PTm n) :
    Γ ⊢[PRAAx] coefficients (normalized P m) m ≐ coefficients P m := by
  apply sequence_eq_of_entries
  ipra_enter [hi] using [subst_coefficients,subst_normalized]
  exact (coefficient_lookup _ _ _ hi).eqTrans ((embed_congr (normalized_at _ _ _ hi)).eqTrans
    ((embed_recode _).eqTrans (coefficient_lookup _ _ _ hi).eqSymm))

theorem read_normalized (P m : PTm n) :
    Γ ⊢[PRAAx] scalarRows (rows (normalized P m) m) m ≐ coefficients P m :=
  (read_rows _ _).eqSymm.eqTrans (coefficients_normalized _ _)

theorem read_constant_by_one (F q z : PTm n) {m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) :
    let P := quotient (rows F m) (constant q m) (constant scalarOne m) m
    Γ ⊢[PRAAx] evaluate (scalarRows (rows (normalized P m) m) m) z ≐ embed q :=
  (evaluate_congr (read_normalized _ _) (.eqRefl _)).eqTrans
    (constant_by_one q z hm (sequence_length body m F) (shaped F m))

#print axioms read_rows
#print axioms coefficients_normalized
#print axioms read_constant_by_one

end LeanProofs.IPRA.Analysis.RationalScalarRows
