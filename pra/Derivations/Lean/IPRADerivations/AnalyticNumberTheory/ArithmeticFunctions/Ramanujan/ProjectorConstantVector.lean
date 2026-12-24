import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RationalProjector
import IPRADerivations.Core.BindTactic

/-! # The rational Ramanujan projector kills constant vectors

The full subgroup average has every coordinate equal to 1/N.
Scaling it by A/(1/N) gives the recoded constant vector, even when
the original code A is unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalDivision (divide subst_divide multiply_divide_cancel multiply_one_left multiply_zero_right)
open RationalFiniteSum (sum_well_formed)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarOne)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalNonzero (nonzero_fraction_of_pos)
open RationalNormalForm (wellFormed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N c : PTm n}

theorem subgroupAverage_full_at (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx] entry (subgroupAverage N N one) c ≐ normalize (ZT.ofNat one) N := by
  refine (subgroupAverage_at N N one c hc).eqTrans ?_
  ipra_rw [eqb_of_eq (Division.rem_by_one c)] using [subst_normalize,ZT.subst_ofNat]

theorem rationalProjector_annihilate_constant (A X : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hc : Γ ⊢[PRAAx] lt c N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift X) (var 0) ≐ Syn.shift A)) :
    Γ ⊢[PRAAx] rationalCoordinate (cyclicTensor N) N (rationalProjector N) X c ≐ scalarZero := by
  let T := cyclicTensor N
  let E := rationalProjector N
  let H := subgroupAverage N N one
  let s := divide A (normalize (ZT.ofNat one) N)
  have hn := le_trans Common.one_le_two hN
  have kill : Γ ⊢[PRAAx] rationalCoordinate T N E H c ≐ scalarZero :=
    ipra_chain [← rational_product_at T N E H c hc,
      entry_congr (rationalProjector_annihilate_subgroup_right hn (Common.mul_one_right N).eqSymm hN)
        (.eqRefl c), rational_zero_at N c hc]
  have wf : Γ ⊢[PRAAx] wellFormed (rationalCoordinate T N E X c) := sum_well_formed _ _ _
  refine ipra_chain [
    ← normalize_fixed_point _ wf, ← multiply_one_left _,
    ← rational_coordinate_scale_right T N scalarOne E X c,
    rational_coordinate_congr_right T N E _ (rationalScale N s H) c ?_,
    rational_coordinate_scale_right T N s E H c,
    multiply_congr (.eqRefl s) kill, multiply_zero_right s]
  ipra_bind i hi with [hn] shifting [N,A,X] using [s,H,subst_rationalScale,subst_scalarOne,
    subst_subgroupAverage,subst_divide,subst_normalize,ZT.subst_ofNat]
  let b := normalize (ZT.ofNat one) N'
  have nz := nonzero_fraction_of_pos (le_refl one) hn
  exact ipra_chain [
    rational_scale_at N' scalarOne X' i hi,
    multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi), multiply_one_left A',
    ← multiply_divide_cancel A' b nz,
    ← multiply_congr (.eqRefl (divide A' b)) (subgroupAverage_full_at hi),
    ← rational_scale_at N' (divide A' b) (subgroupAverage N' N' one) i hi]

#print axioms subgroupAverage_full_at
#print axioms rationalProjector_annihilate_constant

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
