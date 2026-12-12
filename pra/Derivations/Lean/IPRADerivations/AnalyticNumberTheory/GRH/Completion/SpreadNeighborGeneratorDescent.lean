import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratorAtlas

/-! A dimension criterion in terms of vanishing products.

On a live marked entry the local map tests involve just the forward
matrix and rows of the inverse multiplied by p². The two generator
tests on the latter use the opposite halves of the dual split
coordinates. The generator criterion does not ask for a preimage,
a lifted column, a line parameter, or a trace inverse. The split
coordinate identities and the global geometric, shell, and counting
assumptions are still inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborIntegralBasis (Basis)
open SpreadNeighborTraceInverse (matrix)
open SpreadNeighborAtlas (bound live)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def generatorAt (A : Program) (seed places : PTm 1) (F G : PTm 2) (U : Basis)
    (E : PTm 1) (p i s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      generatorTests T (B.chosenMaps F G E) U places (Syn.shift p) (Syn.shift i)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift x))

theorem coordinates_at (A : Program) (seed split places : PTm 1) (F G : PTm 2)
    (U : Basis) (E : PTm 1) (i s x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := A.dualProgram seed split places G (matrix U places)
    let p := inst1 split (pairT i x)
    (Γ ⊢[PRAAx] J.generatorAt seed places F G U E p i s x) →
    (Γ ⊢[PRAAx] J.coordinateAt seed places F G U E p i s x) := by
  intro J p h
  ipra_obtain ⟨l,e,dim,items⟩ := h
  refine .andI l (.andI e (.andI dim ?_))
  unfold p
  ipra_enter [hb,hl] with [hp] using [Fermat.subst_prime,subst_inst1]
  have w := items.allOpen
  simp only [p,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (coordinate_chart A seed split places F G U E _ _ _ hp r.andE₂)

def generatorDescent (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (U : Basis) (E : PTm 1) (x D a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    let f := inst1 places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      A.generatorAt seed places F G U E p i (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem coordinates_of_generators (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (U : Basis) (E : PTm 1) (x D a k s : PTm n) :
    let J := A.dualProgram seed split places G (matrix U places)
    (Γ ⊢[PRAAx] J.generatorDescent seed split places scale F G U E x D a k s) →
    (Γ ⊢[PRAAx] J.coordinateDescent seed split places scale F G U E x D a k s) := by
  intro J g
  ipra_enter [hi]
  ipra_obtain ⟨hp,room,h,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (coordinates_at A seed split places F G U E _ _ _ hp h) shell))

theorem dimension_of_generators (A : Program) (seed split places scale : PTm 1)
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
    (Γ ⊢[PRAAx] J.generatorDescent seed split places scale F G U E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_coordinates A seed split places scale F G U E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (coordinates_of_generators A seed split places scale F G U E x D a k (two*ρ+one) v) card

#print axioms dimension_of_generators

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
