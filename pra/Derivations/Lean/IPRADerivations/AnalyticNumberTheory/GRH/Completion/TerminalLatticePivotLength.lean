import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotScalar

/-! The scalar test requires powers only through m·v+1. The
bound counts a denominator of p^v once per independent column. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed embed_multiply embed_congr embed_zero embed_canonical)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedMatrix (same sameRow lift mul symm trans compose refl lift_product subst_lift subst_same)
open TerminalIndexedRatio (clock subst_clock)
open TerminalLatticeSpan (generated subst_generated all_agree)
open TerminalLocalDiagonal (diagonal subst_diagonal)
open TerminalIndexSplit (scaleMatrix subst_scaleMatrix)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero determinant_integral)
open GaussianRationalFiberVandermonde (table_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem integral_scalar (p v m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralMatrix p (clearing p v m) m := by
  have t : Γ ⊢[PRAAx] integral p (ratio p v zero) := by
    unfold ratio
    ipra_rw [pw_zero p] using [RationalIntegerNormalization.subst_normalize,
      RationalDeterminantPrimeIntegral.subst_integral]
    exact TerminalLocalCoefficient.integer _ _ hp
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,t] using [Fermat.subst_prime,subst_clearing,
    RationalDeterminantPrimeIntegral.subst_integral]
  ipra_scope [i,j] sh Δ shifting [p,v,m]
  have a : Δ ⊢[PRAAx] cell (clearing p' v' m') i j ≐ TerminalLocalDiagonal.entry (ratio p' v' zero) i j := by
    refine (table_lookup TerminalLocalDiagonal.body m' m' _ i j hi hj).eqTrans ?_
    ipra_eval [TerminalLocalDiagonal.body]
  refine TerminalLocalCoefficient.transfer _ a ?_
  ipra_by_cases e : i ≐ j with *
  · exact TerminalLocalCoefficient.transfer _ (select_one _ _ _ (eqb_of_eq e)) t
  · exact TerminalLocalCoefficient.transfer _ (select_zero _ _ _ (eqb_of_ne e))
      (TerminalLocalCoefficient.integer _ _ hp)

private theorem numerator (x : ZT n) (m v : PTm n)
    (h : Γ ⊢[PRAAx] ZT.eq x (ZT.ofNat m * ZT.ofNat v)) (z : Γ ⊢[PRAAx] x.neg ≐ zero) :
    Γ ⊢[PRAAx] x.pos ≐ m*v := by
  change Γ ⊢[PRAAx] x.pos + (m*zero+zero*v) ≐ m*v+zero*zero+x.neg at h
  ipra_rw [z] at h
  exact (show Γ ⊢[PRAAx] x.pos ≐ x.pos + (m*zero+zero*v) by ipra_ring).eqTrans (h.eqTrans (by ipra_ring))

theorem length_eq (p v m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] limit p (clearing p v m) m ≐ succ (m*v) :=
  congrSucc (numerator _ m v (TerminalLocalDiagonal.valuation p m v zero hp).andE₂
    (denominator_valuation_zero _ _ hp (determinant_integral _ _ _ hp (integral_scalar _ _ _ hp))))

#print axioms length_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
