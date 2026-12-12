import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualSweep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAffineCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutValue

/-! Read the extension on an affine argument, eliminating the
group ranking. The lookup tests membership of the argument
itself and the value on success uses its actual trace. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (args subst_args)
open SpreadClassMass (unitPhase subst_unitPhase)
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (natScale subst_natScale)
open GaussianRationalHorner (qzero subst_qzero)
open SpreadKrylov (cut subst_cut cut_before cut_after)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianRationalSyntheticDivision (qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lookupAt (D : PTm 3) (E : PTm 2) (p N s m a z : PTm n) :=
  locate D E p N s m z (affine p N s a)

ipra_subst lookupAt

theorem reverse_at (D : PTm 3) (E : PTm 2) (p N s m a B z : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] belongs p N s (affine p N s a)) :
    Γ ⊢[PRAAx] inst2 (reverseIndex D E) (affineRank p N s a) (layoutData p N s m B z) ≐
      lookupAt D E p N s m a z := by
  refine (reverse_index _ _ _ _ _ _ _ _ _).eqTrans ?_
  have e := (word_rank _ _ _ _ f h).andE₂
  unfold affineRank lookupAt
  ipra_rw [e] using [subst_locate]

theorem read_extension (D : PTm 3) (E : PTm 2) (p N s m a B z d : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt a (volume p N s))
    (h : Γ ⊢[PRAAx] belongs p N s (affine p N s a)) :
    Γ ⊢[PRAAx] inst2 (extension D E) (affineRank p N s a) (pairT d (layoutData p N s m B z)) ≐
      cut (lookupAt D E p N s m a z) (pw p m) (unitPhase p zero (tracePair p N s B a)) qzero := by
  refine (extension_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [reverse_at D E p N s m a B z f h] using [subst_cut,subst_unitPhase,subst_inst2]
  ipra_cases (lt_or_le (lookupAt D E p N s m a z) (pw p m)) as [hit,miss] with [f,ha]
  · refine (cut_before _ _ hit).eqTrans (Prf.eqTrans (phase_congr _ ?_) (cut_before _ _ hit).eqSymm)
    exact (form_code _ _ _ _ _ _ _ _).eqTrans
      (pair_congr _ _ _ (.eqRefl _) (recover_argument D E p N s m z a f ha hit))
  · exact (cut_after _ _ miss).eqTrans (cut_after _ _ miss).eqSymm

#print axioms reverse_at
#print axioms read_extension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
