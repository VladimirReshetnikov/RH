import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselNormalize

/-! The split-level comparison from the original moment
inequality and the amplitude identities. The translation law
is needed only on the individual errors. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadClassPairing (combination subst_combination)
open SpreadMatrixTrace (same)
open SpreadMatrixCompression renaming energy → massSq
open SpreadClassMass (price)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadLevelScale (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem identify (A U T : PTm 2) (G P b d a z y M X : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] errors A U T G d a z y) (ha : Γ ⊢[PRAAx] compressed A G P b d a M X) :
    Γ ⊢[PRAAx] same (combination firstRow T G d P y) (ordered U G b P z d M X) d d := by
  unfold same
  ipra_enter [hi] with [hb,h,ha] using [subst_combination,subst_ordered,subst_errors,subst_compressed]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,hb,h,ha] using [subst_combination,subst_ordered,subst_errors,subst_compressed]
  exact identify_at A U T _ _ _ _ _ _ _ _ _ _ _ hb hi hj h ha

theorem before_of_moment (U V S A T : PTm 2) (G b P z d M X Q R F N J u a y : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal Q N) (hr : Γ ⊢[PRAAx] coisometry R J N)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F N (d*d)))
    (h : Γ ⊢[PRAAx] samples V S T Q R (weights firstRow G P) F N J G d u y)
    (he : Γ ⊢[PRAAx] errors A U T G d a z y) (ha : Γ ⊢[PRAAx] compressed A G P b d a M X) :
    Γ ⊢[PRAAx] before U G (coefficient b) P z d M X :=
  before_of_samples U V S firstRow T G b P z d M X Q R F N J u P y hb hd hj hp hr budget h
    (identify A U T _ _ _ _ _ _ _ _ _ (le_trans (Common.one_le_succ one) hb) he ha)

#print axioms identify
#print axioms before_of_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
