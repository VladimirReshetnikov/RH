import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKrylovReduction

/-! # Full block bases suffice at every rank

The rank assumption is used only for bases with at least two
columns per block and at least two blocks. Rank induction recovers
all cosets through half the dimension, then duality handles the rest. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size subst_args subst_mul
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal (degreeCode lowerCode)
open PackedRectangle (subst_frameTest)
open RationalFiniteSum (sum)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b g i j : PTm n}

def fullKrylovCosets (p N : PTm n) :=
  let q := Syn.shift p
  let m := Syn.shift N
  Fm.all (le (var 0) (monus m (var 0)) ⟶ Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift m) one) ⟶
    le two (var 1) ⟶ fullKrylovAt (Syn.shift q) (Syn.shift m) (var 1) (var 0)))

ipra_subst fullKrylovCosets [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_fullKrylovAt]

theorem fullKrylovCosets_at (d : Γ ⊢[PRAAx] fullKrylovCosets p N)
    (hl : Γ ⊢[PRAAx] le b (monus N b)) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p N one)) :
    Γ ⊢[PRAAx] le two b ⟶ fullKrylovAt p N b g := by
  ipra_elim d at b with [hl] using [fullKrylovCosets,Syn.subst_up_shift,Tuple.subst_total,subst_fullKrylovAt]
    at g with [hg] using [Tuple.subst_total,subst_fullKrylovAt]

theorem krylov_induction (hf : Γ ⊢[PRAAx] field p N) (d : Γ ⊢[PRAAx] fullKrylovCosets p N) :
    Γ ⊢[PRAAx] smallerCosets degreeCode lowerCode p N N (canonicalData p N) := by
  apply coset_rank_induction
  unfold rankReduction
  ipra_enter [hb,hl,ih] with [hf,d] using [subst_field,subst_fullKrylovCosets,subst_canonicalData,
    subst_smallerCosets,subst_allCosetsZero]
  unfold allCosetsZero
  ipra_enter [hg] with [hf,hb,hl,ih,d] using [subst_field,subst_fullKrylovCosets,Tuple.subst_total,
    subst_canonicalData,subst_smallerCosets,subst_cosetSum]
  exact krylov_reduce hf hb hl hg ih (fullKrylovCosets_at d hl hg)

theorem disjoint_of_full_krylov (hf : Γ ⊢[PRAAx] field p N) (d : Γ ⊢[PRAAx] fullKrylovCosets p N) :
    Γ ⊢[PRAAx] disjointCosets degreeCode lowerCode p N (canonicalData p N) := by
  have s := krylov_induction hf d
  unfold disjointCosets
  ipra_enter [hb,hl] with [s] using [subst_smallerCosets,subst_disjointAt,subst_canonicalData]
  have all := smallerCosets_at s (half_proper hb hl) hb hl
  unfold disjointAt
  ipra_enter [hg,_frame] with [all] using [subst_allCosetsZero,Tuple.subst_total,subst_frameTest,
    subst_lowerLeft,subst_tupleWord,subst_cosetSum,subst_canonicalData]
  exact allCosetsZero_at all hg

theorem canonical_krylov_radical (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (d : Γ ⊢[PRAAx] fullKrylovCosets p N) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket degreeCode lowerCode)) (pw (pw p b) (monus N b))
      (pairT x (tupleData p N (canonicalData p N))) ≐ scalarZero :=
  canonical_disjoint_radical hf hb h hi hj (disjoint_of_full_krylov hf d)

#print axioms fullKrylovCosets_at
#print axioms krylov_induction
#print axioms disjoint_of_full_krylov
#print axioms canonical_krylov_radical

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
