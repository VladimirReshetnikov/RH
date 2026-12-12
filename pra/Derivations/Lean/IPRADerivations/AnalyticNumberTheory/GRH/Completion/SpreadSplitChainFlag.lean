import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainTable

/-! Every accepted change of basis gives the flag required in
the finite basis count. The same claim holds for a reference
key and an individual basis key. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (cut cut_before cut_after subst_cut)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)
open SpreadKrylov (flag cutAt crossing subst_crossing subst_cutAt units extraLevels sameProduct)
open SpreadClassMass (pred_pos residue_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_crossing (F : PTm 2) (p r k s d g l x i t : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (ht : Γ ⊢[PRAAx] lt t (r+r)) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (high : Γ ⊢[PRAAx] lt t (inst2 (levelTable F) i x))
    (pass : Γ ⊢[PRAAx] chainBit p r k s d g ≐ one) :
    Γ ⊢[PRAAx] crossing (chainTable F) (levelTable F) (scalarTable F) p (dimension r k) x i t := by
  ipra_rw [level_entry _ _ _ _ _ _ _ _ _ _ src] at high
  unfold crossing
  ipra_enter [hj,low] with [src,hp,hl,ht,hi,high,pass] using [subst_chainData,subst_dimension,
    subst_chainLevel,subst_chainBit,subst_inst3]
  ipra_rw [level_entry _ _ _ _ _ _ _ _ _ _ src] at low
  ipra_rw [table_entry _ _ _ _ _ _ _ _ _ _ _ src,scalar_entry _ _ _ _ _ _ _ _ _ _ src]
    using [subst_cell,subst_chainScalar]
  have e := chain_crossing _ _ _ _ _ _ _ _ _ _ hp hl ht hi hj high low pass
  exact (Euler.rem_small hp (Euler.rem_lt hp _)).eqTrans e

theorem chain_flag (F : PTm 2) (p r k s d g l x : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (pass : Γ ⊢[PRAAx] chainBit p r k s d g ≐ one) :
    Γ ⊢[PRAAx] flag (chainTable F) (levelTable F) (scalarTable F) p (dimension r k) (r+r) x := by
  unfold flag
  ipra_enter [ht] with [src,hp,hl,pass] using [subst_chainData,subst_dimension,subst_chainBit,subst_cutAt]
  refine .andI ?_ ?_
  · exact (level_entry _ _ _ _ _ _ _ _ _ _ src).eqTrans
      (cut_before _ _ (Order.succ_le_succ (le_of_lt ht)))
  · unfold cutAt
    ipra_enter [hi,high] with [src,hp,hl,pass,ht] using [subst_chainData,subst_dimension,
      subst_chainBit,subst_crossing]
    exact table_crossing _ _ _ _ _ _ _ _ _ _ _ src hp hl ht hi high pass

theorem chain_levels (F : PTm 2) (p r k s d g l x : PTm n)
    (src : Γ ⊢[PRAAx] inst2 F zero x ≐ chainData p r k s d g l) :
    Γ ⊢[PRAAx] inst2 (levelTable F) (r+r) x ≐ r+r ⋏
      extraLevels (levelTable F) (dimension r k) (r+r) r x := by
  refine .andI ((level_entry _ _ _ _ _ _ _ _ _ _ src).eqTrans (cut_before _ _ (le_refl _))) ?_
  unfold extraLevels
  ipra_enter [hi,extra] with [src] using [subst_chainData,subst_dimension]
  exact (level_entry _ _ _ _ _ _ _ _ _ _ src).eqTrans (cut_after _ _ extra)

#print axioms chain_flag
#print axioms chain_levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
