import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDescending
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCandidateSeries

/-! The complement range check disappears for a descending table.
The node in the lower list is specified by an upper class and
marked column, independently of both the choice of orientation and
the number of isometric copies of that node. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassNeighbors (degree)
open SpreadNeighborAtlas (owner label live bound subst_live subst_bound)
open SpreadNeighborIsometries (chart)
open SpreadNeighborLattice (preserves)
open SpreadNeighborRepresentative (tag)
open SpreadNeighborFiniteAtlas (Tables family)
open SpreadNeighborSource (dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ranges (B : Tables) (J y : PTm n) :=
  Fm.all (live B.atlas (var 0) (Syn.shift y) ⟶
    lt (inst2 B.complement (var 0) (Syn.shift y)) (Syn.shift J))

def mapAt (B : Tables) (p i f M N d x : PTm n) :=
  let U := B.matrices
  let A := B.atlas
  let y := pairT (inst2 B.complement d x) x
  (label A d x ≐ tag (family B) p i f d x) ⋏ chart U A N d x ⋏
    preserves B.forms M N (pairT zero (pairT (owner d) x)) (pairT one y) (inst2 U.map d x) ⋏
    SpreadNeighborFiniteChart.chart B.basis B.change B.first B.second p i f N (pairT d x) y
      (inst2 U.map d x) (inst2 U.inverse d x) (inst2 B.lifts d x) (inst2 B.parts d x)

def mapsAt (A : Program) (p i f y : PTm n) :=
  let M := inst1 A.params.forms y
  let N := inst1 A.base.size y
  let B := A.install.finalTables
  lt zero M ⋏ le (dimension A.install.source y) N ⋏ (inst1 A.labels y ≐ degree p i f) ⋏
    Fm.all (lt (var 0) (bound B.atlas (Syn.shift y)) ⟶ live B.atlas (var 0) (Syn.shift y) ⟶
      mapAt B (Syn.shift p) (Syn.shift i) (Syn.shift f)
        (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift y))

def descent (A : Program) (split : PTm 1) (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let p := inst1 split (pairT i (Syn.shift x))
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.mapsAt p i (Syn.shift f) (pairT (succ i) (Syn.shift x)) ⋏
      A.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

variable {A : Program} {seed split : PTm 1} {i x y p f J k s D a : PTm n}

theorem range_at (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (g : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x)) :
    let B := A.descend seed
    Γ ⊢[PRAAx] ranges B.install.finalTables (inst1 B.install.counts (pairT i x)) (pairT (succ i) x) := by
  intro B
  ipra_enter [hl] with [ht,g] using [subst_level,subst_inst1,subst_live]
  exact (assigned (A := A) (seed := seed) ht g hl).andE₁

theorem promote (u : Γ ⊢[PRAAx] ranges A.install.finalTables J y)
    (h : Γ ⊢[PRAAx] A.mapsAt p i f y) :
    Γ ⊢[PRAAx] A.atlasTests p i f J y := by
  ipra_obtain ⟨a,b,c,q⟩ := h
  refine .andI a (.andI b (.andI c ?_))
  exact .allI (.impI (.impI (.andI (u.allOpen.wk.wk.impE Prf.hyp0)
    ((q.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0))))

theorem maps_supply (h : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (v : Γ ⊢[PRAAx] (A.descend seed).mapsAt p i f (pairT (succ i) x)) :
    let B := A.descend seed
    Γ ⊢[PRAAx] B.atlasTests p i f (inst1 B.install.counts (pairT i x)) (pairT (succ i) x) := by
  have hi : Γ ⊢[PRAAx] lt i (inst1 (A.sized seed).height x) := le_trans (le_succ_self _) ht
  have g : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x) := by
    ipra_elim h at i with [hi] using [subst_level]
  exact promote (range_at ht g) v

theorem candidates_of_descent (h : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (k+s) (inst1 A.height x))
    (v : Γ ⊢[PRAAx] (A.descend seed).descent split x D f a k s) :
    Γ ⊢[PRAAx] (A.descend seed).candidates split x D f a k s := by
  ipra_enter [hi] with [h,ht] using [subst_frames,subst_inst1]
  ipra_obtain ⟨hp,room,g,r⟩ := v.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (maps_supply h (by ipra_le sl ht + sl hi) g) r))

#print axioms candidates_of_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
