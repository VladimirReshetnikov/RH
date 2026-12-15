import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationExpansion

/-! Evaluate a padded list of residue representatives against the original Gaussian filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (natural_size difference ordered residues)

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_multiply canonical_axis_roundtrip)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalJetDivisibility (coefficient subst_coefficient)
open VectorJet (residue subst_residue)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr sum_canonical)
open GaussianRationalHorner (evaluate)
open GaussianRationalSyntheticDivision (qmul_zero_left qadd_congr)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside
  exponent_outside)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon filling_polynomial_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_at (f : PTm 2) (x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (VectorGrid.monomial f) i (pairT z x) ≐ inst2 f i x * pw z i := by
  ipra_eval [VectorGrid.monomial]
  exact congrMul (congrInst2 f (.eqRefl i) (snd_pair _ _)) (.eqRefl _)

theorem embedded_at (f : PTm 2) (i x : PTm n) :
    inst2 (RationalGaussianRealPart.embedBody (natCode f)) i x = embed (natCode (inst2 f i x)) := by
  simp only [RationalGaussianRealPart.embedBody,inst2,subst_embed,subst_natCode]

def coefficients (f : PTm 2) (x p k F r d J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ inst2 f (var 0) (Syn.shift x) ≐
    residue (pw (Syn.shift p) (Syn.shift k))
      (fstT (coefficient (Syn.shift F) (Syn.shift r) (Syn.shift d) (var 0))))
ipra_subst coefficients [Syn.subst_shift,Syn.shift_subst,subst_residue,subst_coefficient]

theorem filling (f : PTm 2) (x p k F r d J z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (wide : Γ ⊢[PRAAx] lt (fillingHorizon F (succ d) r) J)
    (terms : Γ ⊢[PRAAx] coefficients f x p k F r d J) :
    Γ ⊢[PRAAx] qAgrees p k
      (evaluate (fillingPolynomial F (succ d) r) (embed (natCode z)))
      (embed (natCode (VectorGrid.value f J x z))) := by
  have eval := padded (fillingPolynomial F (succ d) r) _ J (embed (natCode z))
    (filling_polynomial_length F (succ d) r) wide
  have e := (RationalGaussianRealPart.embed_sum (Γ := Γ) (natCode (VectorGrid.monomial f)) J
    (pairT z x)).eqSymm.eqTrans
    (embed_congr (RationalSumConstants.sum_nat_codes (VectorGrid.monomial f) J (pairT z x)))
  refine q_agree_congr eval.eqSymm e (q_agree_sum _ _ _ _ _ _ _ hp ?_)
  ipra_enter [hj] with [hp] using [subst_prime,subst_data,subst_pairT,subst_fillingPolynomial,
    subst_fillingHorizon,subst_embed,subst_natCode]
  rw [embedded_at]
  exact q_agree_congr (body_at _ _ _ _).eqSymm
    (embed_congr (natCode_congr (monomial_at _ _ _ _).eqSymm))
    (term _ _ _ _ _ _ _ _ hp (terms.allOpen.wk.impE hj))

#print axioms monomial_at
#print axioms embedded_at
#print axioms filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
