import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction

/-! # Evaluate an encoded polynomial at a vector of Gaussian rationals

The coefficient buffer stores its entries in descending order. Read
them in increasing order of the encoded exponent, with its radix digits
specifying the multiplicities of the corresponding variables. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (raw_one_left)
open GaussianTranslatedNonconstant (recode recode_canonical)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteSum (sum subst_sum multiply_body_at)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside)
open GaussianRationalMatrixFiniteSums (deltaSum sum_delta_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (w b N : PTm n) := pairT w (pairT b N)
ipra_subst point

def weight : PTm 2 :=
  monomial (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem weight_at (w b N e : PTm n) :
    Γ ⊢[PRAAx] inst2 weight e (point w b N) ≐ monomial w b N e := by
  ipra_eval [weight,point,subst_monomial]

def terms : PTm 2 :=
  qmul (inst2 weight (var 0) (fstT (var 1)))
    (exponentCoefficient (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

def value (w b N P d : PTm n) :=
  sum terms (succ d) (pairT (point w b N) (pairT P d))
ipra_subst value

theorem term_at (w b N P d e : PTm n) :
    Γ ⊢[PRAAx] inst2 terms e (pairT (point w b N) (pairT P d)) ≐
      qmul (monomial w b N e) (exponentCoefficient P d e) := by
  ipra_eval [terms,point,weight,subst_monomial,subst_qmul,subst_exponentCoefficient,subst_inst2]

theorem weight_delta (w b N d i a : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] deltaSum (GaussianRationalFiniteSum.multiplyBody weight) d i
      (pairT a (point w b N)) ≐ qmul a (monomial w b N i) := by
  have read := (multiply_body_at (Γ := Γ) weight a i (point w b N)).eqTrans
    (qmul_congr (.eqRefl _) (weight_at _ _ _ _))
  exact (sum_delta_canonical _ _ _ _ hi
    (GaussianRationalHorner.canonical_congr read (qmul_canonical _ _))).eqTrans read

theorem value_congr (w b N : PTm n) {P Q d k : PTm n}
    (h : Γ ⊢[PRAAx] P ≐ Q) (g : Γ ⊢[PRAAx] d ≐ k) :
    Γ ⊢[PRAAx] value w b N P d ≐ value w b N Q k := by
  ipra_rw [h,g] using [subst_value]

theorem value_singleton (w b N a : PTm n) :
    Γ ⊢[PRAAx] value w b N (singleton a) zero ≐ recode a := by
  refine GaussianRationalFiniteSum.sum_singleton terms _ ?_ (recode_canonical _)
  refine (term_at _ _ _ _ _ _).eqTrans ((qmul_congr (monomial_zero _ _ _) ?_).eqTrans
    (raw_one_left _))
  exact (exponent_inside _ _ _ (le_refl zero)).eqTrans
    ((entry_congr (.eqRefl _) (monus_self _)).eqTrans (singleton_lookup _))

#print axioms value_singleton
#print axioms weight_at
#print axioms term_at
#print axioms weight_delta
#print axioms value_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
