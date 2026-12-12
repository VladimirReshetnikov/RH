import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDualDescent

/-! Descending dimensions from a two-sided split coordinate chart.
The trace inverse is the computed trace matrix of the inverse
transpose U, using only U.first and U.second. The two finite
coordinate identities depend on the complement alone. The marked
maps still require the raw split, integrality and the two local
line tests per column. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegralBasis (Basis)
open SpreadNeighborLiftMatrix (lift)
open SpreadNeighborIntegral (integral)
open SpreadNeighborTraceInverse (coordinates matrix trace_inverse)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborAtlas (bound live)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateTests (T : Tables) (W : Matrices) (U : Basis) (places : PTm 1)
    (p i N d x : PTm n) :=
  let y := pairT (succ i) x
  let u := pairT (inst2 T.complement d y) y
  let X := SpreadNeighborLiftMatrix.cleared (inst2 W.inverse d y) N (p*p)
  let f := inst1 places x
  lineMatrix T p i f N d y (inst2 W.map d y) ⋏
    coordinates T.basis U i f N (p*p) u ⋏
    integral X N ⋏ liftColumns T p i f N d y (lift (matrix U places) N (p*p) u X)

theorem dual_of_coordinates (T : Tables) (W : Matrices) (U : Basis) (places : PTm 1)
    (p i N d x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] coordinateTests T W U places p i N d x) :
    Γ ⊢[PRAAx] dualTests T W (matrix U places) p i (inst1 places x) N d (pairT (succ i) x) := by
  ipra_obtain ⟨fw,c,rest⟩ := h
  have pos := le_trans Common.one_le_two (two_square hp.andE₁)
  exact .andI fw (.andI (trace_inverse T.basis U places N (p*p) i x _ pos c) rest)

def coordinateAt (A : Program) (seed places : PTm 1) (F G : PTm 2) (U : Basis)
    (E : PTm 1) (p i s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      coordinateTests T (B.chosenMaps F G E) U places (Syn.shift p) (Syn.shift i)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift x))

theorem dual_at (A : Program) (seed places : PTm 1) (F G : PTm 2) (U : Basis)
    (E : PTm 1) (p i s x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] A.coordinateAt seed places F G U E p i s x) :
    Γ ⊢[PRAAx] A.dualAt seed F G (matrix U places) E p i (inst1 places x) s x := by
  ipra_obtain ⟨l,e,dim,items⟩ := h
  refine .andI l (.andI e (.andI dim ?_))
  ipra_enter [hb,hl] with [hp] using [Fermat.subst_prime,subst_inst1]
  have w := items.allOpen
  simp only [Syn.shift,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (dual_of_coordinates _ _ U places _ _ _ _ _ hp r.andE₂)

def coordinateDescent (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (U : Basis) (E : PTm 1) (x D a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    let f := inst1 places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      A.coordinateAt seed places F G U E p i (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem duals_of_coordinates (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (U : Basis) (E : PTm 1) (x D a k s : PTm n)
    (g : Γ ⊢[PRAAx] A.coordinateDescent seed split places scale F G U E x D a k s) :
    Γ ⊢[PRAAx] A.dualDescent seed split scale F G (matrix U places) E x D (inst1 places x) a k s := by
  ipra_enter [hi] using [subst_inst1]
  ipra_obtain ⟨hp,room,h,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (dual_at A seed places F G U E _ _ _ _ hp h) shell))

theorem dimension_of_coordinates (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (U : Basis) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let J := A.dualProgram seed split places G (matrix U places)
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.coordinateDescent seed split places scale F G U E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_duals A seed split places scale F G (matrix U places) E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (duals_of_coordinates J seed split places scale F G U E x D a k (two*ρ+one) v) card

#print axioms dimension_of_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
