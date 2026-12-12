import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReverseLabel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRawDescent

/-! Descending with computed reverse labels. The geometric input
uses a raw split per marked vector, finite modular tests on the
oriented charts, and the independent lower count on the square
shell. It supplies neither a reverse tag nor a degree identity. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (bound live)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def geometryAt (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (p i a s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      modular T (B.chosenMaps F G E) (Syn.shift p) (Syn.shift i) (Syn.shift a)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

def geometricDescent (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.geometryAt seed F G E p i (Syn.shift f) (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem splits_of_geometry (A : Program) (seed split places : PTm 1) (F G : PTm 2) (E : PTm 1)
    (i s x : PTm n) :
    let B := A.labeled seed split places
    let f := inst1 places x
    let p := inst1 split (pairT i x)
    (Γ ⊢[PRAAx] B.geometryAt seed F G E p i f s x) →
    (Γ ⊢[PRAAx] B.splitsAt seed F G E p i f s x) := by
  intro B f p h
  ipra_obtain ⟨l,e,dim,rows⟩ := h
  refine .andI l (.andI e (.andI dim (.andI (places_degree split places i x) ?_)))
  refine .allI (.impI (.impI (.andI ?_ ((rows.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0))))
  unfold p f
  simp only [Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ]
  exact labeled_at A seed split places (var 0) (Syn.shift i) (Syn.shift x)

theorem labeled_descent (A : Program) (seed split places scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D a k s : PTm n) :
    let B := A.labeled seed split places
    (Γ ⊢[PRAAx] B.geometricDescent seed split scale F G E x D (inst1 places x) a k s) →
    (Γ ⊢[PRAAx] B.rawDescent seed split scale F G E x D (inst1 places x) a k s) := by
  intro B g
  ipra_enter [hi] using [subst_inst1]
  ipra_obtain ⟨hp,room,h,shell⟩ := g.allOpen.wk.impE hi
  simp only [Syn.shift,subst_inst1] at h room shell
  exact .andI hp (.andI room (.andI
    (splits_of_geometry A seed split places F G E _ _ _ h) shell))

theorem dimension_of_geometry (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let J := A.labeled seed split places
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.geometricDescent seed split scale F G E x D f a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_splits J seed split scale F G E
    R d L b q r N k f ρ w u H P Q B C x D W a arith hd clock h ht ha
    (labeled_descent A seed split places scale F G E x D a k (two*ρ+one) v) card

#print axioms dimension_of_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
