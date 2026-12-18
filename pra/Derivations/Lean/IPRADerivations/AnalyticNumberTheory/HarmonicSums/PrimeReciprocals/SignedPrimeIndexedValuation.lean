import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeValuationBound
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

/-! # One valuation estimate for all rows over an outer index -/

set_option autoImplicit false
set_option maxHeartbeats 840000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L H X n m : PTm 1} {t : PTm 2}

def smallOrder (H X : PTm 1) := le one H ⋏ le H (pw two (monus X two))

theorem indexed_local_height (hw : s.w = column M L) (hf : s.F = fact L)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hx : Γ ⊢[PRAAx] le two X) (size : Γ ⊢[PRAAx] smallOrder H X)
    (h : indexed Γ m ⊢[PRAAx] localAllowance t n s.index.N s.index.c (atIndex H)) :
    indexed Γ m ⊢[PRAAx] (finiteValues t).each s.index n
      (ZT.ofNat (atIndex X*atIndex (s.U*s.F))) := by
  have col : s.index.w = column (atIndex M) (atIndex L) := by
    change sndB s.w = _
    rw [hw,index_column]
  have idx : s.index.F = fact (atIndex L) := by
    change atIndex s.F = _
    rw [hf]
    simp only [atIndex,scalarAt,fact,subst_ap2,PTm.subst_zero]
  have hu : Γ ⊢[PRAAx] le one s.U := OrderTactics.one_le_of_mul_left ht
  have room : Γ ⊢[PRAAx] le (monus X two+two) X :=
    le_congr (add_comm _ _) (eq_add_of_le hx).eqSymm (le_refl _)
  have all : Γ ⊢[PRAAx] le one s.U ⋏ le one M ⋏ le (M*s.N) L ⋏ le one H ⋏
      le H (pw two (monus X two)) ⋏ le (monus X two+two) X :=
    .andI hu (.andI hm (.andI hl (.andI size.andE₁ (.andI size.andE₂ room))))
  have paid : indexed Γ m ⊢[PRAAx] le one s.index.U ⋏ le one (atIndex M) ⋏
      le (atIndex M*s.index.N) (atIndex L) ⋏ le one (atIndex H) ⋏
      le (atIndex H) (pw two (monus (atIndex X) two)) ⋏
      le (monus (atIndex X) two+two) (atIndex X) := by
    simpa only [Scale.index,atIndex,scalarAt,Fm.subst_and,subst_le,PTm.subst_mul,PTm.subst_add,
      PTm.subst_monus,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero] using at_index m all
  rw [show atIndex (s.U*s.F) = s.index.U*s.index.F from PTm.subst_mul _ _ _]
  ipra_rcases paid as ⟨u,g,clock,pos,cap,err⟩
  exact local_height col idx u g clock pos cap err h

#print axioms indexed_local_height

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
