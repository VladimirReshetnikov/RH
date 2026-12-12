import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealShares

/-! Read the initial split at the real grid's external datum. The only
sign hypothesis is on the tail of the actual signed weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialShares

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open GaussianPositiveRealArithmetic (positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialSplit (agree)
open RHContourMellinWindow (weight weightBody weight_at data subst_data subst_weight)
open RHContourRealIndex (indexed read)
open RHContourRealShares (shares on_tail)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable (h : Grid)

def tail {n : ℕ} (M N x p C E K κ f : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift M) (var 0) ⟶
    positive (weight h (var 0) (Syn.shift x) (Syn.shift p) (Syn.shift C)
      (Syn.shift E) (Syn.shift K) (Syn.shift κ) (Syn.shift f)))

ipra_subst tail [Syn.shift_subst,Syn.subst_shift,subst_weight]

theorem from_tail {Γ : List (Fm PTm 1)} (M N x p C E K κ f y : PTm 1)
    (payload : Γ ⊢[PRAAx] y ≐ data x p C E K κ f)
    (pos : Γ ⊢[PRAAx] tail h M N x p C E K κ f) :
    Γ ⊢[PRAAx] agree (indexed (shares h) y) (indexed (weightBody h) y) M N (var 0) := by
  unfold agree
  ipra_enter [hi,hm] with [payload]
  have row := (pos.allOpen.wk.wk.impE hi).impE hm
  have shift : (scalarAt y (var 1) : PTm 2) = Syn.shift y := by
    change scalarAt y (Syn.shift (var 0 : PTm 1)) = _
    unfold Syn.shift
    rw [← subst_scalarAt,scalarAt_var]
  rw [read,read,shift]
  unfold Syn.shift
  refine (congrInst2 (shares h) (.eqRefl _) payload).eqTrans
    (.eqTrans ?_ (congrInst2 (weightBody h) (.eqRefl _) payload).eqSymm)
  exact (on_tail h (var 0) _ _ _ _ _ _ _ row).eqTrans (weight_at h (var 0) _ _ _ _ _ _ _).eqSymm

#print axioms from_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialShares
