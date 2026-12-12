import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselErrorRows

/-! Lift a permutation to a product by applying it to the last
coordinate and keeping the quotient. No bound on the number
of blocks is needed for the two program identities. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (boundedRange inverseLaw contract range_at inverse_at
  subst_boundedRange subst_inverseLaw subst_contract)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def onBlocks (f : PTm 2) : PTm 2 :=
  let G := fstT (sndT (var 1))
  quo (var 0) G * G + inst2 f (rem (var 0) G) (var 1)

theorem on_blocks (f : PTm 2) (i g G u : PTm n) :
    let x := pairT g (pairT G u)
    Γ ⊢[PRAAx] inst2 (onBlocks f) i x ≐ quo i G * G + inst2 f (rem i G) x := by
  dsimp only
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT g (pairT G u)] (onBlocks f) ≐ _
  simp only [onBlocks,quo,rem,subst_ap2,PTm.subst_add,PTm.subst_mul,subst_inst2,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair,fst_pair]

theorem on_packed (f : PTm 2) (a j g G u : PTm n)
    (hj : Γ ⊢[PRAAx] lt j G) :
    let x := pairT g (pairT G u)
    Γ ⊢[PRAAx] inst2 (onBlocks f) (a*G+j) x ≐ a*G + inst2 f j x := by
  intro x
  have qr := BlockSum.qr_block (i := a) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) hj
  exact (on_blocks f _ _ _ _).eqTrans
    (congrAdd (congrMul qr.andE₁ (.eqRefl _)) (congrInst2 f qr.andE₂ (.eqRefl _)))

theorem twice (f h : PTm 2) (i g k G u : PTm n)
    (hp : Γ ⊢[PRAAx] le one G)
    (hf : Γ ⊢[PRAAx] boundedRange f G (pairT g (pairT G u))) :
    let x := pairT g (pairT G u)
    let y := pairT k (pairT G u)
    Γ ⊢[PRAAx] inst2 (onBlocks h) (inst2 (onBlocks f) i x) y ≐
      quo i G * G + inst2 h (inst2 f (rem i G) x) y := by
  intro x y
  have r := range_at _ _ _ _ hf (div_mod_at (x := i) (Common.pos_of_one_le hp)).andE₂
  exact (congrInst2 (onBlocks h) (on_blocks f _ _ _ _) (.eqRefl _)).eqTrans
    (on_packed h _ _ _ _ _ r)

#print axioms on_blocks
#print axioms on_packed
#print axioms twice

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
