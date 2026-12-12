import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMarkedAtlas

/-! Assemble all records of one descending step. The modular tests
still concern oriented images. Each raw split uses only the owner
and marked column, with the same target for every orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassNeighbors (degree subst_degree)
open SpreadNeighborAtlas (label live bound subst_live subst_bound)
open SpreadNeighborFiniteAtlas (family)
open SpreadNeighborRepresentative (tag)
open SpreadNeighborSource (dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitEntry (B : Program) (F G : PTm 2) (E : PTm 1) (p i a s d z y : PTm n) :=
  let T := B.connect.install.finalTables
  (label T.atlas d y ≐ tag (family T) p i a d y) ⋏
    B.rawSplit T.matrices F G E s d z y ⋏
    modular T (B.chosenMaps F G E) p i a (inst1 B.base.size y) d y

def splitsAt (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (p i a s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    (inst1 A.labels y ≐ degree p i a) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.splitEntry F G E (Syn.shift p) (Syn.shift i) (Syn.shift a) (Syn.shift s)
        (var 0) (Syn.shift z) (Syn.shift y))

variable {A : Program} {seed : PTm 1} {F G : PTm 2} {E : PTm 1} {x i p a s : PTm n}

theorem dimension_previous (A : Program) (i x : PTm n) :
    Γ ⊢[PRAAx] dimension A.source (pairT (succ i) x) ≐ inst1 A.base.size (pairT i x) := by
  change Γ ⊢[PRAAx] inst1 A.base.size (inst1 previous (pairT (succ i) x)) ≐ _
  ipra_rw [previous_at] using [subst_inst1]

theorem maps_of_splits (f : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (g : Γ ⊢[PRAAx] A.splitsAt seed F G E p i a s x) :
    Γ ⊢[PRAAx] ((A.installTurns seed F G E).descend seed).mapsAt p i a (pairT (succ i) x) := by
  ipra_obtain ⟨l,e,dim,labels,rows⟩ := g
  refine .andI l (.andI ?_ (.andI labels ?_))
  · exact le_congr (dimension_previous ((A.installTurns seed F G E).descend seed).install i x).eqSymm
      (.eqRefl _) dim
  · rw [installed]
    ipra_enter [hb,hl] with [f,ht,hp,e,dim,labels] using [subst_frames,subst_inst1,Fermat.subst_prime,
      subst_degree,subst_live,subst_bound]
    have w := rows.allOpen
    simp only [Syn.shift,subst_pairT,PTm.subst_succ] at w
    ipra_obtain ⟨code,raw,tests⟩ := (w.wk.wk.impE hb).impE hl
    have r := map_of_split (A := A) (seed := seed) (a := Syn.shift a) (s := Syn.shift s) F G E f ht hl hp
      labels e dim code raw tests
    rw [installed] at r
    exact r

#print axioms maps_of_splits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
