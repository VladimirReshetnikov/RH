import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProductDegree
import IPRADerivations.Core.Chain

/-! # Interpolation away from the roots of a nonzero polynomial

The product of the excluded polynomial with the difference vanishes
on the entire grid of the combined degree. The coefficient scan for
a product of nonzero polynomials then forces the difference to vanish.
The original coefficient buffers can have arbitrary raw entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialCancellation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalFiniteGridIdentity (grid subst_grid grid_length grid_lookup point_canonical
  finite_grid_zero)
open GaussianRationalFiniteRoots (roots evaluate_congr)
open GaussianRationalGridCoefficientEquality (difference subst_difference difference_length
  difference_evaluation difference_canonical difference_coefficient bounded_coefficient_range)
open GaussianRationalHorner (qzero canonical evaluate subst_qzero subst_canonical subst_evaluate
  horner_canonical)
open GaussianRationalPolynomialDegree (nonzeroCoefficients allZero flag_cases all_zero_of_flag_zero
  flag_zero_of_all_zero nonzero_of_flag_one)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialProductDegree (product_success)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qmul_zero_left qmul_zero_right
  canonical_coefficient_at)
open GaussianRationalValueEquality (recode_eq_iff_difference_zero)
open GaussianTranslatedNonconstant (recode recode_eq zero_prefix_at zero_prefix_horner)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G C D H N z i : PTm n}

def agree (G C D : PTm n) :=
  Fm.all (canonical (var 0) ⟶ neg (evaluate (Syn.shift G) (var 0) ≐ qzero) ⟶
    evaluate (Syn.shift C) (var 0) ≐ evaluate (Syn.shift D) (var 0))

ipra_subst agree [Syn.subst_shift,Syn.shift_subst,subst_canonical,subst_qzero,subst_evaluate]

theorem agree_at (h : Γ ⊢[PRAAx] agree G C D) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] neg (evaluate G z ≐ qzero)) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate D z := by
  ipra_elim h at z with [hc,hz] using [agree,subst_canonical,subst_qzero,subst_evaluate]

theorem cancel_zero (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (h : Γ ⊢[PRAAx] allZero (product G C H N) (H+N)) :
    Γ ⊢[PRAAx] allZero C N := by
  refine .orE (flag_cases C N) (all_zero_of_flag_zero _ _ Prf.hyp0) ?_
  have e := (product_success _ _ _ _ nz.wk (nonzero_of_flag_one C N Prf.hyp0)).eqSymm
  exact .botE _ (succ_ne_zero (e.eqTrans (flag_zero_of_all_zero _ _ h.wk)))

theorem product_zero (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (hc : Γ ⊢[PRAAx] length C ≐ succ N) (hd : Γ ⊢[PRAAx] length D ≐ succ N)
    (h : Γ ⊢[PRAAx] agree G C D) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] evaluate (product G (difference C D N) H N) z ≐ qzero := by
  refine (product_evaluation _ _ _ _ _ len (difference_length _ _ _)).eqTrans ?_
  refine .orE (eq_or_ne (evaluate G z) qzero) ?_ ?_
  · exact ipra_chain [qmul_congr Prf.hyp0 (.eqRefl _),qmul_zero_left _]
  · have e := agree_at h.wk hz.wk Prf.hyp0
    have a := (difference_evaluation _ _ _ z hc.wk hd.wk).eqTrans
      ((qsub_congr e (.eqRefl _)).eqTrans (GaussianCoefficientNormOrder.qsub_self _))
    exact ipra_chain [qmul_congr (.eqRefl _) a,qmul_zero_right _]

theorem difference_zero (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (hc : Γ ⊢[PRAAx] length C ≐ succ N) (hd : Γ ⊢[PRAAx] length D ≐ succ N)
    (h : Γ ⊢[PRAAx] agree G C D) :
    Γ ⊢[PRAAx] allZero (difference C D N) N := by
  refine cancel_zero nz (finite_grid_zero _ _ (product_length _ _ _ _) ?_)
  ipra_enter [hi] with [len,hc,hd,h] using [roots,subst_length,subst_entry,subst_grid,
    subst_evaluate,subst_product,subst_difference,subst_agree,subst_qzero]
  have r := lt_congr (.eqRefl _) (grid_length _) hi
  exact (evaluate_congr (.eqRefl _) (grid_lookup _ _ r)).eqTrans
    (product_zero len hc hd h (point_canonical _))

/-- Interpolation recovers equality of the recoded raw coefficients. -/
theorem coefficient (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (hc : Γ ⊢[PRAAx] length C ≐ succ N) (hd : Γ ⊢[PRAAx] length D ≐ succ N)
    (h : Γ ⊢[PRAAx] agree G C D) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] recode (entry C i) ≐ recode (entry D i) := by
  have c := canonical_coefficient_at _ _ (difference_canonical C D N)
    (bounded_coefficient_range _ _ _ (difference_length _ _ _) hi)
  refine (recode_eq_iff_difference_zero _ _).iffMpr ?_
  exact ipra_chain [← difference_coefficient _ _ _ _ hd hi,← recode_eq _ c,
    zero_prefix_at _ _ _ (difference_zero len nz hc hd h) (Order.lt_succ_of_le hi)]

/-- The evaluations agree even at roots of G and on noncanonical inputs. -/
theorem evaluate_eq (z : PTm n) (len : Γ ⊢[PRAAx] length G ≐ succ H)
    (nz : Γ ⊢[PRAAx] nonzeroCoefficients G H)
    (hc : Γ ⊢[PRAAx] length C ≐ succ N) (hd : Γ ⊢[PRAAx] length D ≐ succ N)
    (h : Γ ⊢[PRAAx] agree G C D) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate D z := by
  have e : Γ ⊢[PRAAx] evaluate (difference C D N) z ≐ qzero :=
    zero_prefix_horner _ _ _ _ (difference_zero len nz hc hd h)
      (le_congr (difference_length _ _ _).eqSymm (.eqRefl _) (le_refl _))
  have eq := (recode_eq_iff_difference_zero _ _).iffMpr
    ((difference_evaluation _ _ _ _ hc hd).eqSymm.eqTrans e)
  exact ipra_chain [← recode_eq _ (horner_canonical _ _ _),eq,recode_eq _ (horner_canonical _ _ _)]

#print axioms subst_agree
#print axioms agree_at
#print axioms cancel_zero
#print axioms product_zero
#print axioms difference_zero
#print axioms coefficient
#print axioms evaluate_eq

end LeanProofs.IPRA.Analysis.GaussianPolynomialCancellation
