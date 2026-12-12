import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLineMembership
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMembershipDescent

/-! Descending dimension under explicit modular line tests.

For the computed forward matrix and the dual lift matrix, check
integrality and two congruences at every column and place. The
preimages, reverse label, orientation and local change matrix are
computed. The signed trace tests on the inverse still have to be
supplied, along with the raw marked splits, frame data, square
shell estimates and endpoint inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborAtlas (bound live)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lineMatrix (T : Tables) (p i f N d y X : PTm n) :=
  SpreadNeighborLineMembership.matrix T.change
    (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
    p i f N (pairT d y) (pairT (inst2 T.complement d y) y) X

def lineTests (T : Tables) (W : Matrices) (p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let R := inst2 T.lifts d y
  lineMatrix T p i f N d y (inst2 W.map d y) ⋏
    lineMatrix T p i f N d y R ⋏
    SpreadNeighborFiniteChart.rows T.basis p i f N u (inst2 W.inverse d y) R (inst2 T.parts d y)

theorem checks_of_lines (T : Tables) (W : Matrices) (p i f N d y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] lineTests T W p i f N d y) :
    Γ ⊢[PRAAx] membershipTests T W p i f N d y := by
  ipra_obtain ⟨forward,lifts,rows⟩ := h
  exact .andI (SpreadNeighborLineMembership.membership hp forward)
    (.andI (SpreadNeighborLineMembership.membership hp lifts) rows)

def linesAt (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (p i a s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      lineTests T (B.chosenMaps F G E) (Syn.shift p) (Syn.shift i) (Syn.shift a)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

theorem membership_step (A : Program) (seed : PTm 1) (F G : PTm 2) (E : PTm 1) (p i f s x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (h : Γ ⊢[PRAAx] A.linesAt seed F G E p i f s x) :
    Γ ⊢[PRAAx] A.membershipAt seed F G E p i f s x := by
  ipra_obtain ⟨l,e,dim,items⟩ := h
  refine .andI l (.andI e (.andI dim ?_))
  ipra_enter [hb,hl] with [hp] using [Fermat.subst_prime]
  have w := items.allOpen
  simp only [Syn.shift,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (checks_of_lines _ _ _ _ _ _ _ _ hp r.andE₂)

def lineDescent (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.linesAt seed F G E p i (Syn.shift f) (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem membership_of_lines (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) (g : Γ ⊢[PRAAx] A.lineDescent seed split scale F G E x D f a k s) :
    Γ ⊢[PRAAx] A.membershipDescent seed split scale F G E x D f a k s := by
  ipra_enter [hi]
  ipra_obtain ⟨hp,room,h,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (membership_step A seed F G E _ _ _ _ _ hp h) shell))

theorem dimension_of_lines (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.lineDescent seed split scale F G E x D f a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_membership A seed split places scale F G E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (membership_of_lines J seed split scale F G E x D f a k (two*ρ+one) v) card

#print axioms dimension_of_lines

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
