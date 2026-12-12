import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFourier
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! Use blocks of p−1 consecutive indices for the dual sum.
Within each block the scalar changes while the dual matrix
is fixed. This is also the order of the basis counts. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalBlockSums (sum_blocks block_body_at blockTotal)
open SpreadClassMass (unitPhase subst_unitPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseAt (p N s a g x u j : PTm n) :=
  unitPhase p (tracePair p N s (twoSided p N s (reciprocal p N s g) g x) a)
    (rem (u * succ j) p)

def oneBlock (T : PTm 2) (p N s a g x u i t : PTm n) :=
  Fm.all (lt (var 0) (pred (Syn.shift p)) ⟶
    inst2 T (pred (Syn.shift p) * Syn.shift i + var 0) (Syn.shift t) ≐
    phaseAt (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift a)
      (Syn.shift g) (Syn.shift x) (Syn.shift u) (var 0))

def blocks (T X : PTm 2) (p N s a g u H z t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift H) ⟶
    oneBlock T (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift a)
      (Syn.shift g) (inst2 X (var 0) (Syn.shift z)) (Syn.shift u) (var 0) (Syn.shift t))

ipra_subst phaseAt [rem,subst_ap2]
ipra_subst oneBlock [Syn.subst_shift,Syn.shift_subst]
ipra_subst blocks [Syn.subst_shift,Syn.shift_subst]

theorem read_block (T X : PTm 2) (p N s a g u z i t : PTm n)
    (h : Γ ⊢[PRAAx] oneBlock T p N s a g (inst2 X i z) u i t) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalBlockSums.blockBody T) i (pairT (pred p) t) ≐
      inst2 (dualRow X) i (pairT (dualKey p N s a g u) z) := by
  refine (block_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (dualRow_at X _ _ _ _ _ _ _ _).eqSymm)
  ipra_qsum_congr [hj] using [subst_dualKey,subst_twoSided,subst_reciprocal,subst_inst2]
  have e := h.allOpen.wk.impE hj
  simp only [Syn.shift,subst_inst2] at e
  exact e.eqTrans (scalar_at _ _ _ _ _ _ _).eqSymm

theorem block_sum (T X : PTm 2) (p N s a g u H z t : PTm n)
    (h : Γ ⊢[PRAAx] blocks T X p N s a g u H z t) :
    Γ ⊢[PRAAx] sum T (pred p * H) t ≐ comparisonSum X p N s a g u H z := by
  refine (sum_blocks T (pred p) H t).eqTrans ?_
  unfold blockTotal comparisonSum
  ipra_qsum_congr [hi] using [subst_dualKey]
  exact read_block T X _ _ _ _ _ _ _ _ _ (h.allOpen.wk.impE hi)

#print axioms read_block
#print axioms block_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
