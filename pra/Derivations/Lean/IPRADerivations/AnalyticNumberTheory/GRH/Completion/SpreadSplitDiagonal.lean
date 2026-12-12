import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPhaseLevel

/-! Diagonal action of the scalar a on the chain. The exponent
drops by one along each edge. The extra coordinates at the
middle level have the same weight as the central coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

def weight (r k a i : PTm n) :=
  pw a (monus (r+r) (chainLevel r (fromBlock r k i)))

def diagBody : PTm 2 :=
  let y := var 1
  let p := fstT (fstT y)
  let N := sndT (fstT y)
  let z := fstT (sndT y)
  let r := fstT (fstT z)
  let k := sndT (fstT z)
  let a := sndT z
  scaleWord p N (weight r k a (var 0)) (unitVector p N (var 0))

def diagonal (p N s r k a : PTm n) := build diagBody p N s (pairT (pairT r k) a)

ipra_subst weight [pw,subst_ap2]
ipra_subst diagonal

theorem body_at (p N r k a l j : PTm n) :
    Γ ⊢[PRAAx] inst2 diagBody j (args p N (pairT (pairT r k) a) l) ≐
      scaleWord p N (weight r k a j) (unitVector p N j) := by
  unfold args
  ipra_eval [diagBody,subst_scaleWord,subst_weight,subst_unitVector]

theorem diag_column (p N s r k a l j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] column p N (diagonal p N s r k a) l j ≐
      scaleWord p N (weight r k a j) (unitVector p N j) := by
  have e := body_at (Γ := Γ) p N r k a l j
  exact (build_column _ _ _ _ _ _ _ hp hl hj
    (lt_congr e.eqSymm (.eqRefl _) (psmul_lt _ _ _ _ (le_trans Common.one_le_two hp)))).eqTrans e

theorem diag_cell (p N s r k a l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N (diagonal p N s r k a) l i j ≐ rem (weight r k a i * eqb i j) p := by
  refine (build_cell diagBody _ _ _ _ _ _ _ hp hl hi hj).eqTrans ?_
  ipra_rw [body_at] using [subst_digit]
  refine (psmul_coef _ _ _ _ (le_trans Common.one_le_two hp) hi).eqTrans ?_
  change Γ ⊢[PRAAx] rem (weight r k a j * digit p (unitVector p N j) i) p ≐ _
  ipra_rw [unit_digit _ _ _ _ hp hi]
  ipra_cases (eq_or_ne i j) as [hit,miss]
  · ipra_rw [hit] using [subst_weight]
  · ipra_rw [eqb_of_ne miss,eqb_of_ne (Order.ne_symm miss),mul_zero,mul_zero]

#print axioms diag_column
#print axioms diag_cell

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
