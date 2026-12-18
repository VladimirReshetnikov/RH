import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseDigit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentDirection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselFactorization

/-! # Separate the phase from the upper coordinates

The arrow out of the middle chain vertex is in the lowest digit of
the block layout. Its transpose pairs to one with the chain form. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (tracePair unitVector subst_unitVector field)
open SpreadKrylov (cut_before cut_after)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k f v j : PTm n}

def tails (p r k f : PTm n) := pw p (pred (upper r k*f))

def phased (p r k f v j : PTm n) :=
  phaseWord blockDigits p (dimension r k) f (chainForm p r k f) (blockParams r k f) v j

ipra_subst tails [pw,subst_ap2,subst_upper]
ipra_subst phased [subst_phaseWord,subst_dimension,subst_chainForm,subst_blockParams]

theorem upper_pos (k : PTm n) (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le one (upper r k*f) :=
  Common.one_le_mul _ _ (le_congr (.eqRefl _) (block_size r k).eqSymm
    (Common.one_le_mul _ _ hr (block_width r k))) hf

theorem low_address (r k f : PTm n) :
    Γ ⊢[PRAAx] inst3 blockDigits r (rightStart r k) (pairT zero (blockParams r k f)) ≐ zero := by
  have e : Γ ⊢[PRAAx] lt r (rightStart r k) := by ipra_le! using [rightStart]
  refine (block_digit _ _ _ _ _ _).eqTrans ?_
  ipra_rw [index_last _ _ _ _ e (le_refl _) (le_refl _),monus_self,monus_self]
  ipra_ring

theorem low_phase (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] digitTrace blockDigits p (dimension r k) f (chainForm p r k f) (blockParams r k f)
      (unitVector p (upper r k*f) zero) ≐ one := by
  have h1 : Γ ⊢[PRAAx] lt (rightStart r k) (dimension r k) := by
    ipra_le! with [hr] using [rightStart,dimension]
  have h0 : Γ ⊢[PRAAx] lt r (dimension r k) := by ipra_le! using [dimension]
  have val := unit_address (chainForm p r k f) hp (block_returns r k f) hf h1 h0
    (lt_congr (low_address r k f).eqSymm (.eqRefl _) (upper_pos k hr hf))
  dsimp only at val
  ipra_rw [low_address] at val using [subst_unitVector,subst_layout,SpreadSingular.subst_tracePair]
  refine val.eqTrans ((Dilation.chain_value _ _ _ _ _ _ _ hp hf h1 h0).eqTrans ?_)
  have a : Γ ⊢[PRAAx] le (succ r) (rightStart r k) := by ipra_le! using [rightStart]
  have b : Γ ⊢[PRAAx] lt r (succ r) := le_refl _
  have c : Γ ⊢[PRAAx] lt r (r+r) := by ipra_le! with [hr]
  have d : Γ ⊢[PRAAx] monus (rightStart r k) k ≐ succ r :=
    (congrMonus (show Γ ⊢[PRAAx] rightStart r k ≐ succ r+k by unfold rightStart; ipra_ring)
      (.eqRefl k)).eqTrans (add_monus _ _)
  unfold fromBlock
  ipra_rw [cut_after _ _ a,cut_after _ _ (le_refl (rightStart r k)),d,cut_before _ _ b] using [subst_edge]
  exact (cut_before _ _ c).eqTrans (eqb_of_eq (.eqRefl _))

theorem phased_spec (e : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hv : Γ ⊢[PRAAx] lt v (tails p r k f)) (hj : Γ ⊢[PRAAx] lt j p) :
    let w := phased p r k f v j
    Γ ⊢[PRAAx] lt w (pw p (upper r k*f)) ⋏ quo w p ≐ v ⋏
      rankPhase p r k f (pureIndex p r k f w) ≐ j := by
  intro w
  have a := phase_word _ e.andE₁ (upper_pos k hr hf) (low_phase k e.andE₁ hr hf) hv hj
  have h := pureIndex_spec e a.andE₁
  refine .andI a.andE₁ (.andI a.andE₂.andE₁ ?_)
  unfold rankPhase Dilation.phase
  change Γ ⊢[PRAAx] tracePair _ _ _ _ (Dilation.block p r k f (pureSlot p r k f (pureIndex p r k f w))) ≐ j
  ipra_rw [h.andE₂.andE₂] using [Dilation.subst_block,SpreadSingular.subst_tracePair]
  exact a.andE₂.andE₂

#print axioms upper_pos
#print axioms low_address
#print axioms low_phase
#print axioms phased_spec

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
