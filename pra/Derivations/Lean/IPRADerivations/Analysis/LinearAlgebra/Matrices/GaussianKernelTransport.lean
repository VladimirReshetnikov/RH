import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Analysis.RationalArithmetic.Fibers.GaussianRationalCurveFibers
import IPRADerivations.Core.SpecializeTactic

/-! # Null vectors of Gaussian rational matrices

Every vector is null for the zero matrix. Full column rank excludes
the first coordinate vector when the width is positive, and reflects
null vectors through multiplication on the left. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.GaussianKernelTransport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open GaussianRationalRankNullityCriterion (rank full_count_null_zero_at subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_null_iff pullback_at)
open GaussianRationalRowElimination (shape rowDot nullRows subst_shape subst_nullRows subst_dotData dot_body_at)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qone qone_canonical)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem null_of_zero (A b k v : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift k)) ⟶
        cell (Syn.shift (Syn.shift A)) (var 1) (var 0) ≐ qzero))) :
    Γ ⊢[PRAAx] nullRows A b k v := by
  unfold nullRows
  ipra_enter [hi] using [subst_dotData]
  have row := h.allOpen.wk.impE hi
  refine sum_zero_of_terms _ _ _ ?_
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_dotData]
  exact (dot_body_at _ _ _ _).eqTrans
    ((qmul_congr (row.allOpen.wk.impE Prf.hyp0) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem first_nonnull {A b k : PTm n}
    (s : Γ ⊢[PRAAx] shape A b k) (r : Γ ⊢[PRAAx] rank A b k ≐ k) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] neg (nullRows A b k (singleton qone)) := by
  refine .impI (gaussian_one_nonzero.impE ?_)
  have z := full_count_null_zero_at A b k (singleton qone) zero s.wk r.wk Prf.hyp0 hk.wk
  exact ((recode_congr (singleton_lookup _)).eqTrans (recode_eq _ qone_canonical)).eqSymm.eqTrans z

theorem reflect_null (A Z b N k v : PTm n) (s : Γ ⊢[PRAAx] shape A b N)
    (r : Γ ⊢[PRAAx] rank A b N ≐ N) (h : Γ ⊢[PRAAx] nullRows (rightMap A Z b N k) b k v) :
    Γ ⊢[PRAAx] nullRows Z N k v := by
  have u := (right_map_null_iff _ _ _ _ _ _).iffMp h
  unfold nullRows
  ipra_enter [hj] with [s,r,u] using [subst_shape,subst_rank,subst_nullRows]
  have a := full_count_null_zero_at _ _ _ _ _ s r u hj
  exact (recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans
    ((recode_congr (pullback_at _ _ _ _ _ hj).eqSymm).eqTrans a)

#print axioms null_of_zero
#print axioms first_nonnull
#print axioms reflect_null

end LeanProofs.IPRA.Analysis.GaussianKernelTransport
