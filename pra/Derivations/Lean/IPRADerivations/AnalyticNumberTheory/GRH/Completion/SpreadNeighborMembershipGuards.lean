import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborChartReaders

/-! Orientation-by-orientation chart reduction on a descending
rank. Retain the raw marked isometry and the dual trace tests,
and ask only for reverse lattice membership of the two integral
matrices. No image witnesses are supplied in this condition. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (bound live)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def membershipAt (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (p i a s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      membershipTests T (B.chosenMaps F G E) (Syn.shift p) (Syn.shift i) (Syn.shift a)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

theorem images_of_membership (A : Program) (seed split places : PTm 1) (F G : PTm 2) (E : PTm 1)
    (i f s x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    let p := inst1 split (pairT i x)
    (Γ ⊢[PRAAx] J.membershipAt seed F G E p i f s x) →
    (Γ ⊢[PRAAx] J.imagesAt seed F G E p i f s x) := by
  intro J p h
  ipra_obtain ⟨l,e,dim,items⟩ := h
  refine .andI l (.andI e (.andI dim ?_))
  unfold p
  ipra_enter [hb,hl] with [hp] using [Fermat.subst_prime,subst_inst1]
  have w := items.allOpen
  simp only [p,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (tests_of_membership A seed split places _ _ _ _ _ _ hp r.andE₂)

#print axioms images_of_membership

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
