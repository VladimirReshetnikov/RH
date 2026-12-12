import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainEndpoints

/-! The orbit and matrix tests can be stated once per local
index. The accepted representative, the length and the two
references are computed from the tally and the endpoint labels. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (columns reverseRows lastDual fixedLast intertwines composes starts
  firstWord placeKey rows word separatesAt subst_placeKey subst_word)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

structure Charts where
  U : PTm 3
  X : PTm 3
  R : PTm 3
  A : PTm 2
  V : PTm 2
  v : PTm 2

namespace Charts

variable (c : Charts)

def install : ChainList :=
  ⟨c.U,c.X,c.R,c.A,c.V,c.v,reader owner,owner,vectorRef c.V,pairRef c.V c.U,LocalImages.sizes keep⟩

def coordinates (p N z i : PTm n) :=
  intertwines c.U c.X (chainTable (reader owner)) p N z (pairT i z) ⋏
  starts c.U c.v p N z (pairT i z)

def row (p N L t i : PTm n) :=
  let z := placeKey c.V p N L t i
  let x := pairT i z
  let a := inst2 (vectorRef c.V) zero z
  let b := inst2 (pairRef c.V c.U) (word (rows c.U) p N x) z
  let Y := chainTable (reader owner)
  c.coordinates p N z i ⋏ columns c.X c.v p N L z ⋏ reverseRows c.X c.A p N L z ⋏
  lastDual c.A c.U N L (pairT L z) (pairT a z) ⋏
  intertwines c.R Y Y p N (pairT b z) x ⋏ composes c.R c.U p N (pairT b z) x ⋏
  fixedLast c.R p N L x ⋏ separatesAt c.R c.V (rows c.U) p N L t z (lengthAt t) i

def atPlace (p N L t : PTm n) :=
  Fm.all (lt (var 0) (lengthAt (Syn.shift t)) ⟶
    c.row (Syn.shift p) (Syn.shift N) (Syn.shift L) (Syn.shift t) (var 0))

ipra_subst coordinates [SpreadKrylov.subst_intertwines,SpreadKrylov.subst_starts]
ipra_subst row [SpreadKrylov.subst_columns,SpreadKrylov.subst_reverseRows,
  SpreadKrylov.subst_lastDual,SpreadKrylov.subst_intertwines,SpreadKrylov.subst_composes,
  SpreadKrylov.subst_fixedLast,SpreadKrylov.subst_separatesAt]
ipra_subst atPlace [Syn.subst_shift,Syn.shift_subst]

theorem row_at (p N L t i : PTm n)
    (h : Γ ⊢[PRAAx] c.atPlace p N L t) (hi : Γ ⊢[PRAAx] lt i (lengthAt t)) :
    Γ ⊢[PRAAx] c.row p N L t i := by
  ipra_elim h at i with [hi] using [atPlace,subst_lengthAt,subst_row]

theorem change_at (p r k s d l i : PTm n) :
    let t := pairT l (query p r k s d)
    let z := placeKey c.V p (dimension r k) (r+r) t i
    (Γ ⊢[PRAAx] c.atPlace p (dimension r k) (r+r) t) →
    (Γ ⊢[PRAAx] lt i (lengthAt t)) →
    (Γ ⊢[PRAAx] change (reader owner) c.U c.X c.v p r k s d (inst2 owner i z) l z (pairT i z)) := by
  intro t z h hi
  let v := firstWord c.V p (dimension r k) t i
  have pass := owner_valid p r k s d l v i hi
  exact .andI (read_key owner p r k s d l v i)
    (.andI pass.andE₂.andE₁ (c.row_at _ _ _ _ _ h hi).andE₁)

theorem reference_change (p r k s d l i j : PTm n) :
    let t := pairT l (query p r k s d)
    let z := placeKey c.V p (dimension r k) (r+r) t i
    (Γ ⊢[PRAAx] c.atPlace p (dimension r k) (r+r) t) →
    (Γ ⊢[PRAAx] lt j (lengthAt t) ⋏ z ≐ placeKey c.V p (dimension r k) (r+r) t j) →
    (Γ ⊢[PRAAx] change (reader owner) c.U c.X c.v p r k s d (inst2 owner j z) l z (pairT j z)) := by
  intro t z h ref
  ipra_rw [ref.andE₂] using [subst_change,subst_inst2]
  exact c.change_at p r k s d l j h ref.andE₁

#print axioms change_at
#print axioms reference_change

end Charts

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
