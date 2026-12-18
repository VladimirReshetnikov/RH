import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePairings

/-! # Prime corrections and pair tests under a second index

The multiplier, tests and projection can vary with two indices.
The unweighted correction and both discretization clocks are shared. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L S E T n m β d g : PTm 1}
  {ζ : ZT 1} {A : Projection 2} {u f : PTm 2}

theorem indexed_residual (hw : s.w = column M L) (hf : s.F = fact L) (hu : s.U = S*E)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (units : Γ ⊢[PRAAx] ap2 (sumF (f*s.w)) s.N (var 0) ≐ T)
    (price : indexed (indexed Γ m) (atIndex n) ⊢[PRAAx] multiplierPrice s.index.index (multiply d g)
      (atIndex (atIndex M)) (atIndex (two*atIndex β)) ζ)
    (tests : indexed (indexed Γ m) (atIndex n) ⊢[PRAAx] pairedTests s.index.index A u
      (sndB (sndB f)) d g (atIndex (atIndex S))) :
    indexed Γ m ⊢[PRAAx] (finiteValues (A.residual u)).each s.index (atIndex n)
      (ZT.ofNat (two*atIndex β+atIndex (E*T))) := by
  have col : s.index.w = column (atIndex M) (atIndex L) := by
    change sndB s.w = _
    rw [hw,index_column]
  have idx : s.index.F = fact (atIndex L) := by
    change atIndex s.F = _
    rw [hf]
    simp only [atIndex,scalarAt,fact,subst_ap2,PTm.subst_zero]
  have ue : s.index.U = atIndex S*atIndex E := by
    change atIndex s.U = _
    rw [hu]
    exact PTm.subst_mul _ _ _
  have hi : indexed Γ m ⊢[PRAAx] le one (s.index.U*s.index.F) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul,one,PTm.subst_succ,
      PTm.subst_zero] using at_index m ht
  have mi : indexed Γ m ⊢[PRAAx] le one (atIndex M) := by
    simpa only [atIndex,scalarAt,subst_le,one,PTm.subst_succ,PTm.subst_zero] using at_index m hm
  have li : indexed Γ m ⊢[PRAAx] le (atIndex M*s.index.N) (atIndex L) := by
    simpa only [Scale.index,atIndex,scalarAt,subst_le,PTm.subst_mul] using at_index m hl
  rw [show atIndex (E*T) = atIndex E*atIndex T from PTm.subst_mul _ _ _]
  exact residual_price col idx ue hi mi li (index_units m units) price tests

#print axioms indexed_residual

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Projection
