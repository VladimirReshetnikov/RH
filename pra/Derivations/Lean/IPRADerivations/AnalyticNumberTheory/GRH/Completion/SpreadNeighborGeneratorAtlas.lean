import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratorRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSplitDescent

/-! At a marked atlas entry, the forward columns and inverse rows
are checked against the same local generators. These tests refer
only to the given map pair and split coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegralBasis (Basis coordinate shape subst_shape)
open SpreadNeighborLiftMatrix (lift subst_lift subst_cleared)
open SpreadNeighborIntegral (integral column subst_column)
open SpreadNeighborTraceInverse (coordinates matrix)
open SpreadNeighborSplitInverse (right subst_right)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborLocalMembership (basis)
open SpreadNeighborLineMembership (places subst_places)
open SpreadNeighborRowTests (scaled projection integral_of_scaled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorTests (T : Tables) (W : Matrices) (U : Basis) (places : PTm 1)
    (p i N d x : PTm n) :=
  let y := pairT (succ i) x
  let z := pairT d y
  let u := pairT (inst2 T.complement d y) y
  let f := inst1 places x
  integral (inst2 W.map d y) N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N z u (inst2 W.map d y) ⋏
    coordinates T.basis U i f N (p*p) u ⋏
    scaled (inst2 W.inverse d y) N (p*p) ⋏
    onColumns T.change (projection T.basis U.second) (projection T.basis U.first)
      p i f N z u (inst2 W.inverse d y)

theorem forward_matrix (H : SpreadNeighborBasisChange.Basis) (S : PTm 1) (u w : PTm 2)
    (i x d y f N X : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x))) :
    let p := inst1 S (pairT i x)
    let z := pairT d (pairT (succ i) x)
    (Γ ⊢[PRAAx] integral X N) →
    (Γ ⊢[PRAAx] onColumns (basis H S) u w p i f N z y X) →
    (Γ ⊢[PRAAx] SpreadNeighborLineMembership.matrix (basis H S) u w p i f N z y X) := by
  intro p z a h
  refine .andI a ?_
  unfold p z
  ipra_enter [hj] with [hp] using [Fermat.subst_prime,subst_inst1,subst_column,subst_places]
  have v := h.allOpen.wk.impE hj
  simp only [p,z,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at v
  exact SpreadNeighborGeneratorRows.forward H S u w _ _ _ _ _ hp v

theorem inverse_matrix (H : SpreadNeighborBasisChange.Basis) (B U : Basis)
    (S F : PTm 1) (N i x d t G : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x))) :
    let p := inst1 S (pairT i x)
    let z := pairT d (pairT (succ i) x)
    let y := pairT t (pairT (succ i) x)
    let f := inst1 F x
    let R := lift (matrix U F) N (p*p) y (SpreadNeighborLiftMatrix.cleared G N (p*p))
    (Γ ⊢[PRAAx] shape B N (p*p) y) →
    (Γ ⊢[PRAAx] right B U i f N (p*p) y) →
    (Γ ⊢[PRAAx] onColumns (basis H S) (projection B U.second) (projection B U.first) p i f N z y G) →
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      places (basis H S) (coordinate B B.first) (coordinate B B.second)
        (Syn.shift p) (Syn.shift i) (Syn.shift f) (Syn.shift z)
        (column (Syn.shift R) (Syn.shift y) (var 0)))) := by
  intro p z y f R hb g h
  dsimp only [R,p,z,y,f] at hb g ⊢
  ipra_enter [hj] with [hp,hb,g] using [Fermat.subst_prime,subst_inst1,subst_shape,subst_right,
    subst_column,subst_lift,subst_cleared,subst_places]
  have v := h.allOpen.wk.impE hj
  simp only [p,z,y,f,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at v
  exact SpreadNeighborGeneratorRows.inverse H B U S F _ _ _ _ _ _ _ hp hj hb g v

theorem coordinate_chart (A : Program) (seed split places : PTm 1) (F G : PTm 2)
    (U : Basis) (E : PTm 1) (i x d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := A.dualProgram seed split places G (matrix U places)
    let T := (J.descend seed).install.finalTables
    let W := (J.sized seed).chosenMaps F G E
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    let N := inst1 J.base.size y
    (Γ ⊢[PRAAx] generatorTests T W U places p i N d x) →
    (Γ ⊢[PRAAx] coordinateTests T W U places p i N d x) := by
  intro J T W p y N h
  ipra_obtain ⟨a,b,c,g,r⟩ := h
  let t := inst2 T.complement d y
  exact .andI (forward_matrix A.base.change split _ _ i x d _ _ _ _ hp a b)
    (.andI c (.andI (integral_of_scaled g)
      (inverse_matrix A.base.change T.basis U split places N i x d t _ hp
        (integral_shape A.base.basis split A.base.size i x t) c.andE₁ r)))

#print axioms coordinate_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
