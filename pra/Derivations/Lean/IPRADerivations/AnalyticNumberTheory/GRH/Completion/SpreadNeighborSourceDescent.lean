import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceMarked

/-! Dimension bound from the source trace criterion.

The marked-entry tests involve the generator products on the forward
matrix only. The inverse matrix is tested for integrality after
clearing p². Source-class certificates give a left inverse of its
ordinary trace form modulo p², and each complement class carries its
own basis trace agreement. The raw marked split, lower shell count,
frame and cardinality inputs remain. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborAtlas (bound live subst_bound subst_live)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceAt (A : Program) (seed places : PTm 1) (F G : PTm 2) (Z : SourceMatrices)
    (E : PTm 1) (p i s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      sourceTests T (B.chosenMaps F G E) Z (Syn.shift p) (Syn.shift i) (Syn.shift (inst1 places x))
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

theorem source_at_stage (A : Program) (seed split places : PTm 1)
    (F G : PTm 2) (Z : SourceMatrices) (E : PTm 1) (i s x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    let J := A.sourceProgram seed split places F G Z
    let p := inst1 split (pairT i x)
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] lt (succ i) (inst1 J.height x)) →
    (Γ ⊢[PRAAx] J.sourceAt seed places F G Z E p i s x) →
    (Γ ⊢[PRAAx] J.linesAt seed F G E p i (inst1 places x) s x) := by
  intro J p h ht inputs
  ipra_obtain ⟨l,e,dim,items⟩ := inputs
  refine .andI l (.andI e (.andI dim ?_))
  unfold p
  ipra_enter [hb,hl] with [hp,h,ht,l,e,dim] using [Fermat.subst_prime,subst_inst1,subst_frames,
    subst_bound,subst_live]
  have w := items.allOpen
  simp only [p,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (marked_source A seed split places F G Z E _ _ _ _ hp h ht hl l e dim r.andE₁ r.andE₂)

def sourceDescent (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Z : SourceMatrices) (E : PTm 1) (x D a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    let f := inst1 places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      A.sourceAt seed places F G Z E p i (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem lines_of_source_descent (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Z : SourceMatrices) (E : PTm 1) (x D a k s : PTm n) :
    let J := A.sourceProgram seed split places F G Z
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] lt (k+s) (inst1 J.height x)) →
    (Γ ⊢[PRAAx] J.sourceDescent seed split places scale F G Z E x D a k s) →
    (Γ ⊢[PRAAx] J.lineDescent seed split scale F G E x D (inst1 places x) a k s) := by
  intro J h ht g
  ipra_enter [hi] with [h,ht] using [subst_inst1,subst_frames]
  ipra_obtain ⟨hp,room,u,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI
    (source_at_stage A seed split places F G Z E _ _ _ hp h (by ipra_le sl ht + sl hi) u) shell))

theorem dimension_of_source (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Z : SourceMatrices) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let J := A.sourceProgram seed split places F G Z
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.sourceDescent seed split places scale F G Z E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_lines (A.withSource seed split places F G Z) seed split places scale F G E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (lines_of_source_descent A seed split places scale F G Z E x D a k (two*ρ+one) h (le_congr (.eqRefl _) ht.eqSymm (le_refl _)) v) card

#print axioms dimension_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
