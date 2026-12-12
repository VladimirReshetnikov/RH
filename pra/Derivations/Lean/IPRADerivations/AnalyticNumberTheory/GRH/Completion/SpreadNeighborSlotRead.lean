import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDescending

/-! A raw slot at the next lower rank determines the representative
and the shell index that generated it, with no search over marks.
Only the isometry from the selected representative back to that
raw slot needs the finite isometry search. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (owner mark live)
open SpreadNeighborIsometryList (element subst_element selected)
open SpreadNeighborLattice (isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : Program} {seed : PTm 1} {d x y i s t : PTm n}

def provenance (A : Program) (j y : PTm n) :=
  let m := A.capacity y
  pairT (A.reprAt (quo j m) y) (pairT (rem j m) y)

def ingredient (A : Program) (P : PTm 2) : PTm 2 :=
  let y := pairT (succ (fstT (sndT (var 1)))) (sndT (sndT (var 1)))
  inst2 P (var 0) (A.provenance (fstT (var 1)) y)

def representativeMap (A : Program) (x s t : PTm n) :=
  element A.base.forms (inst1 A.params.forms x) (inst1 A.base.size x)
    (inst1 A.params.limit x) (pairT s x) (pairT t x) zero

def inverseMap (A : Program) (x s t : PTm n) :=
  SpreadNeighborIsometrySearch.witness A.base.forms (inst1 A.params.forms x)
    (inst1 A.base.size x) (inst1 A.params.limit x) (pairT s x) (pairT t x)
    (A.representativeMap x s t)

ipra_subst provenance [subst_capacity,subst_reprAt]
ipra_subst representativeMap [subst_inst1,subst_element]
ipra_subst inverseMap [subst_inst1,SpreadNeighborIsometrySearch.subst_witness,subst_representativeMap]

theorem decode_slot (h : Γ ⊢[PRAAx] live A.connect.install.atlas.atlas d y) :
    Γ ⊢[PRAAx] (quo (A.slot d y) (A.capacity y) ≐ owner d) ⋏
      (rem (A.slot d y) (A.capacity y) ≐ mark d) := by
  have g := lt_of_lt_of_le h.andE₂.andE₁ (marks_bound A (owner d) y)
  exact div_mod_unique_at (Common.pos_of_one_le (Common.one_le_succ _)) (congrAdd (mul_comm _ _) (.eqRefl _)) g

theorem provenance_at (h : Γ ⊢[PRAAx] live A.connect.install.atlas.atlas d y) :
    Γ ⊢[PRAAx] A.provenance (A.slot d y) y ≐
      pairT (A.reprAt (owner d) y) (pairT (mark d) y) := by
  have q := decode_slot h
  dsimp only [provenance]
  ipra_rw [q.andE₁,q.andE₂] using [subst_reprAt]

theorem ingredient_at (P : PTm 2) (k : PTm n)
    (h : Γ ⊢[PRAAx] live A.connect.install.atlas.atlas d (pairT (succ i) x)) :
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] inst2 (A.ingredient P) k (pairT (A.slot d y) (pairT i x)) ≐
      inst2 P k (pairT (A.reprAt (owner d) y) (pairT (mark d) y)) := by
  intro y
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT (A.slot d y) (pairT i x)] (A.ingredient P) ≐ _
  simp only [ingredient,subst_inst2,subst_provenance,subst_pairT,PTm.subst_succ,subst_fstT,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst2,subst_provenance]
  exact congrInst2 P (.eqRefl _) (provenance_at h)

theorem chosen_map (h : Γ ⊢[PRAAx] A.related x s t) :
    Γ ⊢[PRAAx] isometry A.base.forms (inst1 A.params.forms x) (inst1 A.base.size x)
      (pairT s x) (pairT t x) (A.representativeMap x s t) (A.inverseMap x s t) :=
  (selected (r := zero) h).andE₂

theorem slot_isometry (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (g : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x)) :
    let y := pairT (succ i) x
    let z := pairT i x
    let B := A.sized seed
    let j := inst2 (A.descend seed).install.base.complement d y
    let r := B.reprAt j z
    let u := B.slot d y
    Γ ⊢[PRAAx] isometry B.base.forms (inst1 B.params.forms z) (inst1 B.base.size z)
      (pairT r z) (pairT u z) (B.representativeMap z r u) (B.inverseMap z r u) :=
  chosen_map (A := A.sized seed) (assigned ht g h).andE₂

#print axioms ingredient_at
#print axioms slot_isometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
