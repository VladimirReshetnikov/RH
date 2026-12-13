import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSparseDistribute

/-! Sparse reduction preserves multiplication of integral polynomials whenever the combined degree lies below the monic relation. This is equality of the full lifted vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral)
open GaussianRationalPolynomialProduct (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sparse_rows_product (q F W A B d e : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    Γ ⊢[PRAAx] sparseRows q F W A B d e ≐ polynomialVector q F W (product A B d e) (d+e) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hw,ha,hb] using [subst_sparseRows,subst_polynomialVector,
    subst_prefixIntegral,subst_product]
  ipra_scope l sh Δ shifting [q,F,W,A,B,d,e]
  refine .eqTrans ?_ (polynomial_vector_at _ _ _ _ _ _ hl).eqSymm
  unfold spacedCoefficient
  ipra_cases (eq_or_ne (rem l W') zero) as [hit,miss] with [hq,hw,ha,hb,hl]
  · have eq := (div_mod_at (x := l) (Common.pos_of_one_le hw)).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _))
    refine (entry_congr (.eqRefl _) eq).eqTrans ?_
    refine (compare_sparse q' F' W' A' B' d' e' _ hq hw (lt_congr eq (.eqRefl _) hl)).eqTrans ?_
    exact (lift_product_coefficient _ _ _ _ _ _ hq ha hb).eqSymm.eqTrans
      ((congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · exact (sparse_gap _ _ _ _ _ _ _ _ hw hl miss).eqTrans
      (mul_eq_zero_of_left (eqb_of_ne miss)).eqSymm

theorem polynomial_mul (p F S H W A B d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] le one W)
    (hF : Γ ⊢[PRAAx] lt (W*(d+e)) F)
    (ha : Γ ⊢[PRAAx] prefixIntegral A d) (hb : Γ ⊢[PRAAx] prefixIntegral B e) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H (polynomialVector q F W A d) (polynomialVector q F W B e) ≐
      polynomialVector q F W (product A B d e) (d+e) :=
  (sparse_distribute p F S H W A B d e hp hw hF).eqTrans
    (sparse_rows_product _ F W A B d e (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hw ha hb)

#print axioms sparse_rows_product
#print axioms polynomial_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
