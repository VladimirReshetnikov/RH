import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalAction
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleRotation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalSampledOrbit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalOrbitCancellation

/-! # The radical orbit sum is invariant under every radical move -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding subst_args
open LeanProofs.IPRA.Analysis
open RationalProjectedEnergy (interval_at hom_mul)
open RationalSignedPairing
open RationalPermutationSum (reindexes subst_reindexes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b X Y g : PTm n}

def radicalAction (rev : Bool) := sampleMove (Tuple.permutation rev) radicalTupleAt

def orbitData (p N b : PTm n) := pairT (radicalData p N b) (Tuple.args p N one)

ipra_subst orbitData [subst_radicalData,Tuple.subst_args]

theorem radical_compose (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hx : Γ ⊢[PRAAx] lt X (pw (pw p b) (monus N b)))
    (hy : Γ ⊢[PRAAx] lt Y (pw (pw p b) (monus N b)))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    let act := fun V i => inst2 (radicalAction false) i (pairT V (orbitData p N b))
    let XY := inst2 (radicalMove false) Y (pairT X (radicalArgs p N b))
    Γ ⊢[PRAAx] act XY g ≐ act Y (act X g) := by
  have hom := radical_hom hf hb
  have e := (radical_move (Γ := Γ) p N b X Y).eqTrans
    ((PackedRectangle.add_comm _ _ _ _ (le_trans Common.one_le_two hf.andE₁)).eqTrans
      (radical_move p N b Y X).eqSymm)
  have t := (congrInst2 _ e (.eqRefl _)).eqTrans (hom_mul hom hy hx)
  have a := Tuple.permutation_assoc hf.andE₁ (interval_at hom.andE₁ hy) (interval_at hom.andE₁ hx) hg
  refine (sampleMove_at _ _ _ _ _ _).eqTrans ?_
  refine (congrInst2 _ (.eqRefl _) (congrPairT t (.eqRefl _))).eqTrans (a.eqTrans ?_)
  exact (congrInst2 _ (sampleMove_at _ _ _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (sampleMove_at _ _ _ _ _ _).eqSymm

theorem radical_total_fixed (f : PTm 2) (y : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N)
    (hx : Γ ⊢[PRAAx] lt X (pw (pw p b) (monus N b)))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    let u := orbitData p N b
    let v := args (pw (pw p b) (monus N b)) u y
    let F := total (radicalAction false) f
    Γ ⊢[PRAAx] inst2 F (inst2 (radicalAction false) g (pairT X u)) v ≐ inst2 F g v := by
  apply Prf.eqSymm
  refine (total_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (total_at _ _ _ _ _ _).eqSymm)
  apply RationalPermutationSum.sum_eq (radical_permutation N b X hf.andE₁)
  unfold reindexes
  ipra_enter [hy] with [hf,hb,hx,hg] using [subst_field,Tuple.subst_total,subst_orbitData,
    subst_radicalArgs,subst_pairT,subst_inst2]
  refine (orbit_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (orbit_at _ _ _ _ _ _).eqSymm)
  refine (moved_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (moved_at _ _ _ _ _).eqSymm)
  exact congrInst2 f (radical_compose hf hb hx hy hg) (.eqRefl _)

theorem radical_invariant (f : PTm 2) (y : PTm n)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    let k := pw (pw p b) (monus N b)
    let u := orbitData p N b
    Γ ⊢[PRAAx] invariant (radicalAction false) (radicalAction true) (total (radicalAction false) f)
      (Tuple.total p N one) k (args k u y) u := by
  dsimp only [invariant]
  ipra_enter [hx] with [hf,hb] using [subst_field,Tuple.subst_total,subst_orbitData,
    subst_args,subst_permutes,subst_reindexes]
  refine .andI (sampleMove_perm (Tuple.permutes_ranks hf.andE₁
    (interval_at (radical_hom hf hb).andE₁ hx))) ?_
  unfold reindexes
  ipra_enter [hg] with [hf,hb,hx] using [subst_field,Tuple.subst_total,subst_orbitData,
    subst_args,subst_pairT,subst_inst2]
  exact radical_total_fixed f _ hf hb hx hg

#print axioms radical_compose
#print axioms radical_total_fixed
#print axioms radical_invariant

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
