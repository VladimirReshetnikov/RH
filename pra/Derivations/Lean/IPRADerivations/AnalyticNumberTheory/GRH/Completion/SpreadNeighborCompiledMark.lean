import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCompiledFamily

/-! The local mark no longer needs basis certificates at the two
representatives. Both are generated even for an arbitrary destination
index. Integrality and the two local coordinate tests concern the
actual matrices and remain explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborAtlas (owner live bound)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceProducts (agrees)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localImage (A : Program) (Z : Family) (T : Tables) (W : Matrices) (p i d x : PTm n) :=
  let y := pairT (succ i) x
  let N := inst1 Z.size y
  let u := pairT (inst2 T.complement d y) y
  let X := inst2 W.map d y
  let f := inst1 Z.places x
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    integral (inst2 (A.ordinaryTable Z.compiled.generated) (SpreadNeighborAtlas.owner d) y) N

theorem compiled_mark (A : Program) (Z : Family) (T : Tables) (W : Matrices) (p i d x : PTm n)
    (h : Γ ⊢[PRAAx] A.localImage Z T W p i d x) :
    Γ ⊢[PRAAx] A.familyMark Z.compiled.generated T W p i d x := by
  ipra_obtain ⟨a,b,c,e⟩ := h
  exact A.generated_mark Z.compiled T W p i d x a b c e
    (Z.compiled_chain _ _) (Z.compiled_chain _ _)

def localMaps (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (i x : PTm n) :=
  let J := A.withFamily Z.compiled.generated
  let B := J.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (J.descend seed).install.finalTables
  Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
    B.markedMap T.matrices F G E (var 0) (Syn.shift z) (Syn.shift y) ⋏
    B.localImage Z T (B.chosenMaps F G E) (inst1 Z.split (Syn.shift z))
      (Syn.shift i) (var 0) (Syn.shift x))

theorem compiled_maps (A R : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (i x : PTm n)
    (e : A.params.forms = R.channels.params.forms)
    (h : Γ ⊢[PRAAx] A.localMaps Z seed F G E i x) :
    Γ ⊢[PRAAx] A.familyAt Z.compiled.generated seed F G E i x := by
  refine .andI ?_ (.andI ?_ ?_)
  · change Γ ⊢[PRAAx] lt zero (inst1 A.params.forms (pairT (succ i) x))
    rw [e]
    exact R.channels_positive _ _
  · change Γ ⊢[PRAAx] inst1 A.params.forms (pairT i x) ≐ inst1 A.params.forms (pairT (succ i) x)
    rw [e]
    exact (R.channels_at i x).eqTrans (R.channels_at (succ i) x).eqSymm
  · refine .allI (.impI (.impI ?_))
    have u := (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
    exact .andI u.andE₁ (compiled_mark _ Z _ _ _ _ _ _ u.andE₂)

#print axioms compiled_mark
#print axioms compiled_maps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
