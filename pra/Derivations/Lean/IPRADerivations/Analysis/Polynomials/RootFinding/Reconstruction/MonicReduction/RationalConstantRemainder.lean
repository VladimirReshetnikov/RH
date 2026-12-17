import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicExactEmbeddingCap
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorDerivativeRemainder

/-! # Monic reduction of a polynomial equal to a constant

More generally, a canonical buffer of the remainder width that evaluates
to the dividend already gives the remainder. Compare the computed
division with the decomposition having quotient zero. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.Analysis.RationalConstantRemainder

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head pad_canonical)
open GaussianRationalHorner (evaluate horner_canonical canonical)
open GaussianRationalMonicReduction (constant constant_length reducedQuotient reducedRemainder
  reduction_evaluation quotient_length remainder_length remainder_canonical)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (zeros zeros_evaluation zeros_length)
open GaussianRationalSyntheticDivision (canonicalCoefficients qone qadd_congr qmul_congr qzero_add qmul_zero_right)
open RationalGaussianEmbedding (embed embed_canonical)
open RationalMonicExactEmbeddingCap (polynomial)
open private singleton_canonical from IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianPowerFactorDerivativeRemainder

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_canonical (a m : PTm n) (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] canonicalCoefficients (constant a m) :=
  pad_canonical _ _ (singleton_canonical a ha)

theorem remainder_of_evaluation (T P R m d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hT : Γ ⊢[PRAAx] length T ≐ succ m) (lead : Γ ⊢[PRAAx] entry T zero ≐ qone)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hR : Γ ⊢[PRAAx] length R ≐ m)
    (hC : Γ ⊢[PRAAx] canonicalCoefficients R)
    (e : Γ ⊢[PRAAx] .all (evaluate (Syn.shift P) (var 0) ≐ evaluate (Syn.shift R) (var 0))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (reducedRemainder T P m d)) (var 0) ≐ entry (Syn.shift R) (var 0)) := by
  refine remainder_coefficients_unique_lengths T (reducedQuotient T P m d) (zeros one) _ R m
    (succ d) zero hT lead (quotient_length _ _ _ _) (zeros_length _) (remainder_length _ _ _ _)
    hR (remainder_canonical _ _ _ _) hC ?_
  unfold sameDecomposition
  ipra_enter with [hm,hT,lead,hP] using [subst_entry,subst_length]
  refine (reduction_evaluation _ _ _ _ _ hm hT lead hP).eqSymm.eqTrans (e.allOpen.eqTrans ?_)
  exact ((qadd_congr ((qmul_congr (.eqRefl _) (zeros_evaluation _ _)).eqTrans (qmul_zero_right _))
    (.eqRefl _)).eqTrans (qzero_add _ (horner_canonical _ _ _))).eqSymm

theorem coefficients (F P q m d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] length P ≐ succ d)
    (e : Γ ⊢[PRAAx] .all (evaluate (Syn.shift P) (var 0) ≐
      evaluate (Syn.shift (constant (embed q) m)) (var 0))) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift (reducedRemainder (polynomial F m) P m d)) (var 0) ≐
        entry (Syn.shift (constant (embed q) m)) (var 0)) :=
  remainder_of_evaluation _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _) h
    (constant_length _ _ hm) (constant_canonical _ _ (embed_canonical _)) e

#print axioms coefficients

end LeanProofs.IPRA.Analysis.RationalConstantRemainder
