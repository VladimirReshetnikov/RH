import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborChartGuards

/-! A descending dimension comparison with computed local changes
and chart sizes. The remaining modular data are the images of
the forward map and of the lifts, and the trace tests of the dual
rows. The list and frame data, raw marked splits, square-shell
estimates and endpoint inequalities are still required. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modularDescent (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.imagesAt seed F G E p i (Syn.shift f) (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem geometric_of_modular (A : Program) (seed split places scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :
    let J := (A.chartsFor split).labeled seed split places
    (Γ ⊢[PRAAx] J.modularDescent seed split scale F G E x D f a k s) →
    (Γ ⊢[PRAAx] J.geometricDescent seed split scale F G E x D f a k s) := by
  intro J g
  ipra_enter [hi]
  ipra_obtain ⟨hp,room,h,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI
    (geometry_of_images A seed split places F G E _ _ _ _ hp h) shell))

theorem dimension_of_images (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let J := (A.chartsFor split).labeled seed split places
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.modularDescent seed split scale F G E x D f a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_geometry (A.chartsFor split) seed split places scale F G E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (geometric_of_modular A seed split places scale F G E x D f a k (two*ρ+one) v) card

#print axioms dimension_of_images

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
