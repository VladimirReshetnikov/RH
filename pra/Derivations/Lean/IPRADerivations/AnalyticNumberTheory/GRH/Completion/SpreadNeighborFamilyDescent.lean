import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyAt

/-! Descend using the actual schedule of rank-dependent trace
forms. At every prime it suffices to test coprimality with the
single reference discriminant. The old representative, the
reciprocal scale and the adjugate multiplier are all computed. -/

set_option autoImplicit false
set_option maxHeartbeats 215000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def familyDescent (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n) :=
  let J := A.withFamily Z
  let B := (J.installTurns seed F G E).descend seed
  referenceTests Z x ⋏
    Fm.all (lt (var 0) (Syn.shift s) ⟶
      let i := Syn.shift k+var 0
      let z := pairT i (Syn.shift x)
      let p := inst1 Z.split z
      let f := inst1 Z.places (Syn.shift x)
      Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
        neg (rem (inst1 Z.discriminant (Syn.shift x)) p ≐ zero) ⋏
        A.familyAt Z seed F G E i (Syn.shift x) ⋏
        B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem volume_of_family_descent (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n)
    (h : Γ ⊢[PRAAx] lt (k+s) (inst1 A.height x))
    (g : Γ ⊢[PRAAx] A.familyDescent Z seed F G E x D a k s) :
    let J := A.withFamily Z
    let B := J.sized seed
    Γ ⊢[PRAAx] J.volumeDescent seed Z.split Z.places Z.adjust F G
      (rankCommon Z.discriminant J.height) (B.ordinaryTable Z)
      (rankQuotient Z.discriminant J.height) E x D a k s := by
  intro J B
  ipra_obtain ⟨r,v⟩ := g
  ipra_enter [hi] with [h,r] using [subst_inst1,subst_referenceTests]
  ipra_obtain ⟨hp,room,good,u,shell⟩ := v.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (rank_unramified Z.discriminant J.height _ hp good) (.andI
    (volume_of_family A Z seed F G E _ _ hp (by ipra_le sl (le_of_lt h) + sl hi) r u) shell)))

def installedFamily (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2) :=
  let B := A.withFamily Z
  let S := (B.sized seed).ordinaryTable Z
  let Q := rankQuotient Z.discriminant B.height
  let Δ := rankCommon Z.discriminant B.height
  B.sourceProgram seed Z.split Z.places F G (traceData B.base.size Z.split Δ S (adjugateData B.base.size S Q))

theorem dimension_of_family (A : Program) (Z : Family) (seed : PTm 1)
    (F G : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 Z.places x
    let J := A.installedFamily Z seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.familyDescent Z seed F G E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  let Y := A.withFamily Z
  have vol := volume_of_family_descent J Z seed F G E x D a k (two*ρ+one)
    (le_congr (.eqRefl _) ht.eqSymm (le_refl _)) v
  exact dimension_of_volume Y seed Z.split Z.places Z.adjust F G (rankCommon Z.discriminant Y.height)
    ((Y.sized seed).ordinaryTable Z) (rankQuotient Z.discriminant Y.height) E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha vol card

#print axioms dimension_of_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
