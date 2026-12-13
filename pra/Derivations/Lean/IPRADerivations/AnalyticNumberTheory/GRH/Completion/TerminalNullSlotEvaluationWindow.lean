import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationGrid

/-! Restrict a sum to a consecutive interval containing its support. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (monomial subst_monomial monomial_zero monomial_succ factor factor_at params subst_params)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum labelRange subst_labelRange)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at weightedCoordinate)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral filling_prefix_integral)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalHorner (qzero subst_qzero)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trim (f : PTm 2) (x r N : PTm n) (h : Γ ⊢[PRAAx] le r N)
    (tail : Γ ⊢[PRAAx] Fm.all (le (Syn.shift r) (var 0) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF f) r x := by
  refine (SumTactics.sum_split_of_le f h).eqTrans (Prf.eqTrans ?_ (add_zero _))
  refine congrAdd (.eqRefl _) (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [_hj] with [tail]
  ipra_scope j sh Δ shifting [r]
  ipra_rw [inst2_offB_pair]
  ipra_specialize tail at (r'+j) as e using [Syn.subst_subst,Syn.up_succ,Syn.inst_succ]
  exact e.impE (le_add_right _ _)

theorem window (f : PTm 2) (x i r N : PTm n) (h : Γ ⊢[PRAAx] le (i+r) N)
    (before : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero))
    (after : Γ ⊢[PRAAx] Fm.all (le (Syn.shift (i+r)) (var 0) ⟶ inst2 f (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF (offB f)) r (pairT i x) :=
  (trim f x (i+r) N h after).eqTrans ((sum_split _ _ _ _).eqTrans
    ((congrAdd (sum_zero_of_bounded _ _ _ before) (.eqRefl _)).eqTrans (zero_add _)))

theorem times_sum (f g : PTm 2) (a x y N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ Syn.shift a * inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ a * ap2 (sumF g) N y := by
  ipra_sum_lin on N [hi]
  exact h.allOpen.wk.impE hi

#print axioms trim
#print axioms window
#print axioms times_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
