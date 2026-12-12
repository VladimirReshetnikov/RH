import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPrimeMarked

/-! A power denominator at the rank suffices for dimension
descent. There are no entrywise modular tests on the inverse
and no fixed exponent to establish independently of the rank. -/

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

def coarseAt (A : Program) (seed places : PTm 1) (F G : PTm 2) (Δ : PTm 1) (S R : PTm 2)
    (E : PTm 1) (p i s x : PTm n) :=
  let B := A.sized seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := (A.descend seed).install.finalTables
  let L := inst1 A.params.forms y
  lt zero L ⋏ (inst1 A.params.forms z ≐ L) ⋏ le (inst1 A.base.size z) (inst1 A.base.size y) ⋏
    Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
      B.rawSplit T.matrices F G E (Syn.shift s) (var 0) (Syn.shift z) (Syn.shift y) ⋏
      coarseTests T (B.chosenMaps F G E) S R (Syn.shift (inst1 Δ x)) (Syn.shift p) (Syn.shift i) (Syn.shift (inst1 places x))
        (inst1 B.base.size (Syn.shift y)) (var 0) (Syn.shift y))

theorem trace_of_coarse (A : Program) (seed split places Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (i s x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x)))
    (good : Γ ⊢[PRAAx] neg (rem (inst1 Δ x) (inst1 split (pairT i x)) ≐ zero)) :
    let p := inst1 split (pairT i x)
    let Z := traceData A.base.size split Δ S R
    let J := A.sourceProgram seed split places F G Z
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] lt (succ i) (inst1 J.height x)) →
    (Γ ⊢[PRAAx] J.coarseAt seed places F G Δ S R E p i s x) →
    (Γ ⊢[PRAAx] J.traceAt seed places F G Δ S R E p i s x) := by
  intro p Z J h ht inputs
  ipra_obtain ⟨l,e,dim,items⟩ := inputs
  refine .andI l (.andI e (.andI dim ?_))
  unfold p
  ipra_enter [hb,hl] with [hp,good,h,ht,l,e,dim] using [Fermat.subst_prime,subst_inst1,
    subst_frames,subst_bound,subst_live]
  have w := items.allOpen
  simp only [p,Syn.shift,subst_inst1,subst_pairT,PTm.subst_succ] at w
  have r := (w.wk.wk.impE hb).impE hl
  exact .andI r.andE₁ (marked_coarse A seed split places Δ F G S R E _ _ _ _ hp good
    h ht hl l e dim r.andE₁ r.andE₂)

def coarseDescent (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Δ : PTm 1) (S R : PTm 2) (E : PTm 1) (x D a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    let f := inst1 places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Δ (Syn.shift x)) p ≐ zero) ⋏
      A.coarseAt seed places F G Δ S R E p i (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem trace_of_coarse_descent (A : Program) (seed split places scale Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (x D a k s : PTm n) :
    let Z := traceData A.base.size split Δ S R
    let J := A.sourceProgram seed split places F G Z
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] lt (k+s) (inst1 J.height x)) →
    (Γ ⊢[PRAAx] J.coarseDescent seed split places scale F G Δ S R E x D a k s) →
    (Γ ⊢[PRAAx] J.traceDescent seed split places scale F G Δ S R E x D a k s) := by
  intro Z J h ht g
  ipra_enter [hi] with [h,ht] using [subst_frames,subst_inst1]
  ipra_obtain ⟨hp,room,good,u,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI good (.andI
    (trace_of_coarse A seed split places Δ F G S R E _ _ _ hp good h
      (by ipra_le sl ht + sl hi) u) shell)))

theorem dimension_of_prime_denominator (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Δ : PTm 1) (H₀ A₀ : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let Z := traceData A.base.size split Δ H₀ A₀
    let J := A.sourceProgram seed split places F G Z
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.coarseDescent seed split places scale F G Δ H₀ A₀ E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f Z J T S arith hd clock h ht ha v card
  exact dimension_of_discriminant A seed split places scale F G Δ H₀ A₀ E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (trace_of_coarse_descent A seed split places scale Δ F G H₀ A₀ E x D a k (two*ρ+one) h
      (le_congr (.eqRefl _) ht.eqSymm (le_refl _)) v) card

#print axioms dimension_of_prime_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
