import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyMarks

/-! At every live mark the family supplies the split layout and
the previous scale. The geometric tests that concern the map itself
are its inverse, preservation of the forms, support of the marked
column and the forward image of that column. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborLattice (inverse preserves)
open SpreadNeighborPadding (supported)
open SpreadNeighborAtlas (live bound owner subst_live subst_bound)
open SpreadMatrixTrace (same)
open SpreadNeighborIsometries (Matrices vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def markedMap (B : Program) (U : Matrices) (F G : PTm 2) (E : PTm 1) (d z y : PTm n) :=
  let u := B.slot d y
  let L := inst1 B.params.forms y
  let M := inst1 B.base.size z
  let N := inst1 B.base.size y
  let X := input F d y
  let Y := input G d y
  let H := inst1 E y
  inverse X Y N ⋏ preserves B.base.forms L N
    (pairT zero (pairT (B.reprAt (owner d) y) y)) (pairT one (pairT u y)) X ⋏
    supported H M ⋏ same (rightMap X (vector U d y) N N one) H N one

theorem raw_of_map (A : Program) (Z : Family) (U : Matrices) (F G : PTm 2) (E : PTm 1)
    (i d x : PTm n) :
    let B := A.withFamily Z
    let y := pairT (succ i) x
    let z := pairT i x
    (Γ ⊢[PRAAx] B.markedMap U F G E d z y) →
    (Γ ⊢[PRAAx] B.rawSplit U F G E (inst1 Z.adjust z) d z y) := by
  intro B y z a
  exact .andI (Z.layouts i x (B.slot d y) (B.reprAt (B.destination d y) z) _) a

def familyAt (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (i x : PTm n) :=
  let J := A.withFamily Z
  let B := J.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (J.descend seed).install.finalTables
  let L := inst1 J.params.forms y
  lt zero L ⋏ (inst1 J.params.forms z ≐ L) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.markedMap T.matrices F G E (var 0) (Syn.shift z) (Syn.shift y) ⋏
      B.familyMark Z T (B.chosenMaps F G E) (inst1 Z.split (Syn.shift z))
        (Syn.shift i) (var 0) (Syn.shift x))

theorem volume_of_family (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2) (E : PTm 1)
    (i x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Z.split (pairT i x)))
    (h : Γ ⊢[PRAAx] le (succ i) (inst1 A.height x))
    (r : Γ ⊢[PRAAx] referenceTests Z x) (g : Γ ⊢[PRAAx] A.familyAt Z seed F G E i x) :
    let J := A.withFamily Z
    let B := J.sized seed
    let p := inst1 Z.split (pairT i x)
    Γ ⊢[PRAAx] J.volumeAt seed Z.places F G (rankCommon Z.discriminant J.height)
      (B.ordinaryTable Z) (rankQuotient Z.discriminant J.height) E p i (inst1 Z.adjust (pairT i x)) x := by
  intro J B p
  ipra_obtain ⟨l,e,items⟩ := g
  refine .andI l (.andI e (.andI (Z.grows i x) ?_))
  unfold p
  ipra_enter [hb,hl] with [hp,h,r] using [Fermat.subst_prime,subst_inst1,
    subst_referenceTests,subst_bound,subst_live]
  have w := items.allOpen
  simp only [Syn.shift,subst_pairT,PTm.subst_succ] at w
  have q := (w.wk.wk.impE hb).impE hl
  exact .andI (raw_of_map B Z _ F G E _ _ _ q.andE₁)
    (volume_of_mark A Z seed (B.chosenMaps F G E) _ _ _ hp h r q.andE₂)

#print axioms volume_of_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
