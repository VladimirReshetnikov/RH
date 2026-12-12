import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborWidth

/-! The remaining atlas conditions on a list of lattice candidates.
Check a complement index, the tag, two rational matrix identities
and the local pairings. Separation, enumeration, widths and the
common-denominator calculations are all internal to the reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassNeighbors (degree subst_degree)
open SpreadNeighborFiniteAtlas (Tables family)
open SpreadNeighborAtlas (owner subst_owner label subst_label live subst_live bound subst_bound)
open SpreadNeighborIsometries (chart subst_chart)
open SpreadNeighborLattice (preserves subst_preserves)
open SpreadNeighborRepresentative (tag subst_tag)
open SpreadNeighborSource (dimension)
open SpreadNeighborDenominator (priced subst_priced)
open SpreadNeighborOrientedAtlas (tables tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def finalTables (A : Program) := tables A.baseTables A.params A.source

def witness (B : Tables) (p i f J M N d x : PTm n) :=
  let U := B.matrices
  let A := B.atlas
  let y := pairT (inst2 B.complement d x) x
  lt (inst2 B.complement d x) J ⋏ (label A d x ≐ tag (family B) p i f d x) ⋏
    chart U A N d x ⋏
    preserves B.forms M N (pairT zero (pairT (owner d) x)) (pairT one y) (inst2 U.map d x) ⋏
    SpreadNeighborFiniteChart.chart B.basis B.change B.first B.second p i f N (pairT d x) y
      (inst2 U.map d x) (inst2 U.inverse d x) (inst2 B.lifts d x) (inst2 B.parts d x)

def atlasTests (A : Program) (p i f J y : PTm n) :=
  let M := inst1 A.params.forms y
  let N := inst1 A.base.size y
  let B := A.install.finalTables
  lt zero M ⋏ le (dimension A.install.source y) N ⋏ (inst1 A.labels y ≐ degree p i f) ⋏
    Fm.all (lt (var 0) (bound B.atlas (Syn.shift y)) ⟶ live B.atlas (var 0) (Syn.shift y) ⟶
      witness B (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift J)
        (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift y))

ipra_subst witness [subst_owner,subst_label,subst_tag,subst_chart,subst_preserves,
  SpreadNeighborFiniteChart.subst_chart]

variable {A : Program} {x d y J i f p : PTm n}

theorem from_witness {M N : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] inst1 A.labels y ≐ degree p i f)
    (k : Γ ⊢[PRAAx] le one (inst1 A.install.den y))
    (u : Γ ⊢[PRAAx] priced A.install.orders A.install.weights J (inst1 A.install.den y)
      (inst1 previous y))
    (w : Γ ⊢[PRAAx] witness A.install.finalTables p i f J M N d y) :
    Γ ⊢[PRAAx] SpreadNeighborOrientedAtlas.record A.install.finalTables p i f J M N d y :=
  .andI w.andE₁ (.andI w.andE₂.andE₁
    (.andI (width_eq (A := A) hp e k u w.andE₁ w.andE₂.andE₁) w.andE₂.andE₂))

theorem all_witnesses {M N : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] inst1 A.labels y ≐ degree p i f)
    (k : Γ ⊢[PRAAx] le one (inst1 A.install.den y))
    (u : Γ ⊢[PRAAx] priced A.install.orders A.install.weights J (inst1 A.install.den y)
      (inst1 previous y))
    (records : Γ ⊢[PRAAx] Fm.all (lt (var 0) (bound A.install.finalTables.atlas (Syn.shift y)) ⟶
      live A.install.finalTables.atlas (var 0) (Syn.shift y) ⟶
      witness A.install.finalTables (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift J)
        (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (bound A.install.finalTables.atlas (Syn.shift y)) ⟶
      live A.install.finalTables.atlas (var 0) (Syn.shift y) ⟶
      SpreadNeighborOrientedAtlas.record A.install.finalTables (Syn.shift p) (Syn.shift i) (Syn.shift f)
        (Syn.shift J) (Syn.shift M) (Syn.shift N) (var 0) (Syn.shift y)) := by
  ipra_enter [hb,hl] with [hp,e,k,u] using [Fermat.subst_prime,subst_inst1,subst_degree,subst_priced,
    subst_bound,subst_live,SpreadNeighborOrientedAtlas.subst_record]
  exact from_witness (A := A) hp e k u ((records.allOpen.wk.wk.impE hb).impE hl)

theorem installed_separation (h : Γ ⊢[PRAAx] A.level y)
    (m : Γ ⊢[PRAAx] lt zero (inst1 A.params.forms y)) :
    Γ ⊢[PRAAx] SpreadNeighborSeparated.separated A.install.baseTables A.install.params
      (inst1 A.frameRows y) (inst1 A.params.forms y) (inst1 A.base.size y) (inst1 A.params.limit y) y := by
  have rows : A.install.baseTables.atlas.rows = A.compact.base.atlas.rows := rfl
  have dim : A.install.baseTables.size = A.compact.base.size := rfl
  have forms : A.install.baseTables.forms = A.compact.base.forms := rfl
  have frames : A.install.baseTables.frames = A.compact.base.frames := rfl
  have params : A.install.params = A.compact.params := rfl
  unfold SpreadNeighborSeparated.separated SpreadNeighborSeparated.apart SpreadNeighborAtlas.count
  rw [rows,dim,forms,frames,params]
  exact separation h m

theorem from_atlas (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] A.level y) (k : Γ ⊢[PRAAx] le one (inst1 A.install.den y))
    (u : Γ ⊢[PRAAx] priced A.install.orders A.install.weights J (inst1 A.install.den y)
      (inst1 previous y))
    (v : Γ ⊢[PRAAx] A.atlasTests p i f J y) :
    Γ ⊢[PRAAx] tests A.install.baseTables A.install.params A.install.source p i f J
      (inst1 A.frameRows y) (inst1 A.params.forms y) (inst1 A.base.size y) (inst1 A.params.limit y) y := by
  ipra_obtain ⟨m,n,e,records⟩ := v
  refine .andI (installed_separation h m) (.andI n (.andI e ?_))
  exact all_witnesses (A := A) (M := inst1 A.params.forms y) (N := inst1 A.base.size y) hp e k u records

theorem from_candidates (h : Γ ⊢[PRAAx] A.frames x) (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (hp : Γ ⊢[PRAAx] Primes.prime p)
    (v : Γ ⊢[PRAAx] A.atlasTests p i f (inst1 A.install.counts (pairT i x)) (pairT (succ i) x)) :
    Γ ⊢[PRAAx] A.install.charts p i f x := by
  have a : Γ ⊢[PRAAx] A.level (pairT (succ i) x) := by
    ipra_elim h at (succ i) with [ht] using [subst_level]
  have b : Γ ⊢[PRAAx] A.install.frames x := compact_frames h
  exact from_atlas hp a (denominator_positive _ b) (adjacent b ht).andE₁ v

#print axioms from_candidates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
