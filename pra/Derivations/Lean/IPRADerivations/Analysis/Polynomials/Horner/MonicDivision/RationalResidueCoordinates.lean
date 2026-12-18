import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueLinear
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueTable
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression

/-! # Read a rational coordinate after reducing modulo a monic relation

Use the scalar remainder algorithm to compute each entry. The
linearity statements only need evaluation identities, so input
polynomials may be supplied at their declared widths. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalResidueCoordinates

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMonicReduction (remainder_length)
open GaussianRationalPolynomialBuffers (added_lookup zeros_lookup)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalGaussianEmbedding (embed)
open RationalMonicResidues (image image_congr reduce_linear reduce_zero)
open RationalPolynomialDot (value)
open RationalPolynomialGaussianEmbedding (coefficients_length)
open RationalScalarRows (rows representative residue row_value subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m A B C s d i : PTm n}

def coord (F m A d i : PTm n) := cell (residue F m A d) i zero

ipra_subst coord [subst_cell,subst_residue]

theorem read (F A d : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (coord F m A d i) ≐ entry (image (rows F m) m A d) i :=
  (row_value _ _ _ hi).eqSymm.eqTrans (entry_congr (representative _ _ _ _ hm) (.eqRefl _))

theorem coord_congr (F d : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (e : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] embed (coord F m A d i) ≐ embed (coord F m B d i) :=
  (read F A d hm hi).eqTrans ((entry_congr (image_congr e) (.eqRefl _)).eqTrans
    (read F B d hm hi).eqSymm)

theorem vanishes (F : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] .all (value (Syn.shift A) (Syn.shift d) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] embed (coord F m A d i) ≐ qzero :=
  (read F A d hm hi).eqTrans
    ((entry_congr (reduce_zero _ _ _ _ hm (coefficients_length _ _) (by
      simpa only [value, Syn.shift, RationalPolynomialGaussianEmbedding.subst_coefficients,
        PTm.subst_succ] using h)) (.eqRefl _)).eqTrans (zeros_lookup _ _ hi))

theorem linear (F : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] .all (value (Syn.shift C) (Syn.shift d) (var 0) ≐
      qadd (value (Syn.shift A) (Syn.shift d) (var 0))
        (qmul (value (Syn.shift B) (Syn.shift d) (var 0)) (Syn.shift s)))) :
    Γ ⊢[PRAAx] embed (coord F m C d i) ≐
      qadd (embed (coord F m A d i)) (qmul s (embed (coord F m B d i))) := by
  have e := reduce_linear (rows F m) m _ _ _ s d hm (coefficients_length A _)
    (coefficients_length B _) (coefficients_length C _) (by
      simpa only [value, Syn.shift, RationalPolynomialGaussianEmbedding.subst_coefficients,
        PTm.subst_succ] using h)
  refine (read F C d hm hi).eqTrans ((entry_congr e (.eqRefl _)).eqTrans
    ((added_lookup _ _ _ _ hi).eqTrans (qadd_congr (read F A d hm hi).eqSymm ?_)))
  refine (GaussianRationalCoefficientScaling.scaled_lookup _ _ _ ?_).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (read F B d hm hi).eqSymm)
  exact le_congr (.eqRefl _) (remainder_length _ _ _ _).eqSymm hi

#print axioms read
#print axioms vanishes
#print axioms linear

end LeanProofs.IPRA.Analysis.RationalResidueCoordinates
