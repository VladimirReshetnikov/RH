import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUnitResidual

/-! # One residual inequality for every index of a bounded family

The prime weights and the two columns are pulled back along the second
projection. A lower bound for the comparison column works uniformly. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.SignedBlocks (subst_zle)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B C : ZB} {v M L : PTm 1} {H : ZT 1}

def pull (A : ZB) : ZB := ⟨sndB A.pos,sndB A.neg⟩

def plainColumn (V : PTm 2) (q p n v D N : PTm 1) : ZB :=
  let z := plainResidual V q p n v D N
  ⟨z.pos,z.neg⟩

theorem total_pull (s : Scale) (A : ZB) :
    ZT.toZ Γ (total s.index (pull A)) = ZT.toZ Γ (atIndexZ (total s A)) := by
  unfold total atIndexZ Scale.index
  rw [ZB.subst_sum,Syn.subst_var]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi] using [subst_sndT]
  apply ZT.derive
  simp only [ZB.toZ_val,weighted,pull,inst2_mul,inst2_sndB]

theorem residualBudget_index (m : PTm 1)
    (h : Γ ⊢[PRAAx] residualBudget s A B v H) :
    indexed Γ m ⊢[PRAAx] residualBudget s.index (pull A) (pull B) (atIndex v) (atIndexZ H) := by
  have a := at_index m h
  unfold residualBudget at a ⊢
  rw [subst_zle,ZT.subst_mul,ZT.subst_sub,ZT.subst_mul,ZT.subst_mul,
    ZT.subst_ofNat,ZT.subst_ofNat,ZT.subst_ofNat] at a
  refine LeanProofs.IPRA.Analysis.PolynomialBisection.zle_congr ?_ rfl a
  simp only [ZT.toZ_mul,ZT.toZ_sub,total_pull]
  rfl

theorem residualBudget_mono (hw : s.w = column M L)
    (major : Γ ⊢[PRAAx] primeMajorant B C s.N)
    (h : Γ ⊢[PRAAx] residualBudget s A B v H) :
    Γ ⊢[PRAAx] residualBudget s A C v H := by
  have price : Γ ⊢[PRAAx] zle (total s B) (total s C) := by
    unfold total
    rw [hw]
    exact weighted_column_le _ _ _ _ _ major
  unfold residualBudget at h ⊢
  ipra_zle zsl h + 𝔞 (s.U*v)*zsl price

#print axioms total_pull
#print axioms residualBudget_index
#print axioms residualBudget_mono

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
