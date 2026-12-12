import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualLayout

/-! On the annihilator of the free entries, the Fourier sum is
constant term by term. Keep its full multiplicity, including any
duplication in the free coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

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
open GaussianRationalRiemannRefinement (constant_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def annihilates (J : PTm 3) (p N s q a z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift q)) ⟶
    tracePair (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift a)
      (layout J (Syn.shift p) (Syn.shift N) (Syn.shift s) (var 0) (Syn.shift z)) ≐ zero)

ipra_subst annihilates [Syn.subst_shift,Syn.shift_subst]

theorem phase_congr (p : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] unitPhase p zero u ≐ unitPhase p zero v := by
  ipra_rw [e] using [subst_unitPhase]

theorem dual_constant (J : PTm 3) (p N s m q a B z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] annihilates J p N s q a z) :
    Γ ⊢[PRAAx] fourier (dualCode J) p N s a (pw p q) (payload p N s m B z) ≐
      natScale (pw p q) (unitPhase p zero (tracePair p N s B a)) := by
  unfold fourier
  refine Prf.eqTrans ?_ (constant_sum _ _)
  ipra_qsum_congr [hi] with [hp] using [subst_args,subst_payload,subst_unitPhase,subst_tracePair]
  have e := h.allOpen.wk.impE hi
  refine (dual_probe _ _ _ _ _ _ _ _ _ hp).eqTrans (phase_congr _ ?_)
  refine (congrAp2 remF ((congrAdd (.eqRefl _) e).eqTrans (add_zero _)) (.eqRefl _)).eqTrans ?_
  exact (Euler.rem_small hp (pair_lt _ _ _ _ _ hp)).eqTrans (cyclic _ _ _ _ _ hp)

#print axioms dual_constant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
