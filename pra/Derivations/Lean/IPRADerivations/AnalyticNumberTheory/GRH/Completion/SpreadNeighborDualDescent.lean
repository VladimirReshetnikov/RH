import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceDescent

/-! Descending dimension from the modular trace inverse.

The marked-neighbor step now computes both the signed numerator
parts and the lifts. The trace condition on each marked record
has been reduced to the right inverse of the complement's split
trace matrix modulo p² and integrality of the cleared inverse.

The hypotheses retain the local line congruences for the forward
matrix and computed lifts, the raw marked split, class frames,
square-shell estimates and endpoint bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (bound live)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualAt (A : Program) (seed : PTm 1) (F G V : PTm 2) (E : PTm 1) (p i a s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      dualTests T (B.chosenMaps F G E) V (Syn.shift p) (Syn.shift i) (Syn.shift a)
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

theorem lines_at (A : Program) (seed split places : PTm 1) (F G V : PTm 2) (E : PTm 1)
    (i f s x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := A.dualProgram seed split places G V
    let p := inst1 split (pairT i x)
    (Γ ⊢[PRAAx] J.dualAt seed F G V E p i f s x) →
    (Γ ⊢[PRAAx] J.linesAt seed F G E p i f s x) := by
  intro J p h
  ipra_obtain ⟨l,e,dim,items⟩ := h
  refine .andI l (.andI e (.andI dim ?_))
  unfold p
  ipra_enter [hb,hl] with [hp] using [Fermat.subst_prime,subst_inst1]
  have w := items.allOpen
  simp only [p,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (dual_chart A seed split places F G V E _ _ _ _ hp r.andE₂)

def dualDescent (A : Program) (seed split scale : PTm 1) (F G V : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.dualAt seed F G V E p i (Syn.shift f) (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem lines_of_duals (A : Program) (seed split places scale : PTm 1)
    (F G V : PTm 2) (E : PTm 1) (x D f a k s : PTm n) :
    let J := A.dualProgram seed split places G V
    (Γ ⊢[PRAAx] J.dualDescent seed split scale F G V E x D f a k s) →
    (Γ ⊢[PRAAx] J.lineDescent seed split scale F G E x D f a k s) := by
  intro J h
  ipra_enter [hi]
  ipra_obtain ⟨hp,room,v,shell⟩ := h.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (lines_at A seed split places F G V E _ _ _ _ hp v) shell))

theorem dimension_of_duals (A : Program) (seed split places scale : PTm 1)
    (F G V : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let J := A.dualProgram seed split places G V
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.dualDescent seed split scale F G V E x D f a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact (dimension_of_lines (A.withDual seed split places G V) seed split places scale F G E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (lines_of_duals A seed split places scale F G V E x D f a k (two*ρ+one) v) card).andE₁

#print axioms dimension_of_duals

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
