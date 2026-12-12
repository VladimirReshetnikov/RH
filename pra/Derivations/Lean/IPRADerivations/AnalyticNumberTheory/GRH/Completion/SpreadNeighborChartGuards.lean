import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborChartPrograms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLabeled

/-! Reduce the finite modular chart to the two image checks and
the dual trace rows. All dimensions, modulus and inverse-row
identities are supplied by the local programs. The image tests
use the actual computed forward map, its inverse and the chosen
family of lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegralBasis (shape)
open SpreadNeighborBasisChange (negative)
open SpreadNeighborBasisProducts (maps)
open SpreadNeighborFiniteChart (localBases)
open SpreadNeighborLocalChart (images)
open SpreadNeighborAtlas (bound live)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageTests (T : Tables) (W : Matrices) (p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let D := SpreadNeighborIntegralBasis.split T.basis (negative T.change) T.change.mark
  let S := maps T.change T.first T.second
  let R := inst2 T.lifts d y
  images D S p i f N (pairT d y) u (inst2 W.map d y) ⋏
    images D S p i f N (pairT d y) u R ⋏
    SpreadNeighborFiniteChart.rows T.basis p i f N u (inst2 W.inverse d y) R (inst2 T.parts d y)

theorem modular_of_images (T : Tables) (W : Matrices) (p i f N d y : PTm n)
    (h : Γ ⊢[PRAAx] shape T.basis N (p*p) (pairT (inst2 T.complement d y) y))
    (g : Γ ⊢[PRAAx] localBases T.change p i f (pairT d y))
    (v : Γ ⊢[PRAAx] imageTests T W p i f N d y) :
    Γ ⊢[PRAAx] modular T W p i f N d y :=
  .andI h (.andI g v)

theorem computed (A : Program) (seed split places : PTm 1) (W : Matrices) (i f d x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := (A.chartsFor split).labeled seed split places
    let T := (J.descend seed).install.finalTables
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    let N := inst1 J.base.size y
    (Γ ⊢[PRAAx] imageTests T W p i f N d y) → (Γ ⊢[PRAAx] modular T W p i f N d y) := by
  intro J T p y N v
  exact modular_of_images T W p i f N d y
    (integral_shape A.base.basis split A.base.size i x (inst2 T.complement d y))
    (all_bases A.base.change split i x d f hp) v

def imagesAt (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (p i a s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      imageTests T (B.chosenMaps F G E) (Syn.shift p) (Syn.shift i) (Syn.shift a)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

theorem geometry_of_images (A : Program) (seed split places : PTm 1) (F G : PTm 2) (E : PTm 1)
    (i f s x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := (A.chartsFor split).labeled seed split places
    let p := inst1 split (pairT i x)
    (Γ ⊢[PRAAx] J.imagesAt seed F G E p i f s x) →
    (Γ ⊢[PRAAx] J.geometryAt seed F G E p i f s x) := by
  intro J p h
  ipra_obtain ⟨l,e,dim,items⟩ := h
  refine .andI l (.andI e (.andI dim ?_))
  unfold p
  ipra_enter [hb,hl] with [hp] using [Fermat.subst_prime,subst_inst1]
  have w := items.allOpen
  simp only [p,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  have v := (w.wk.wk.impE hb).impE hl
  exact .andI v.andE₁ (computed A seed split places _ _ _ _ _ hp v.andE₂)

#print axioms geometry_of_images

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
