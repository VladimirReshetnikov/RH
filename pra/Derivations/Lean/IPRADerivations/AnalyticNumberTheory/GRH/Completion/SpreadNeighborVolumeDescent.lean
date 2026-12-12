import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborVolumeTests

/-! Reduce the determinant input at each mark in the dimension
estimate to the product of the determinants at the previous
rank and on the added summand, with the prescribed scale. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def volumeDescent (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Δ : PTm 1) (S R : PTm 2) (E : PTm 1) (x D a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    let f := inst1 places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Δ (Syn.shift x)) p ≐ zero) ⋏
      A.volumeAt seed places F G Δ S R E p i (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem isometry_of_volume_descent (A : Program) (seed split places scale Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (x D a k s : PTm n)
    (g : Γ ⊢[PRAAx] A.volumeDescent seed split places scale F G Δ S R E x D a k s) :
    Γ ⊢[PRAAx] A.isometryDescent seed split places scale F G Δ S R E x D a k s := by
  ipra_enter [hi]
  ipra_obtain ⟨hp,room,good,u,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI good (.andI
    (isometry_of_volume A seed places Δ F G S R E _ _ _ _ u) shell)))

theorem dimension_of_volume (A : Program) (seed split places scale : PTm 1)
    (F G : PTm 2) (Δ : PTm 1) (H₀ quotient : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 places x
    let Z := traceData A.base.size split Δ H₀ (adjugateData A.base.size H₀ quotient)
    let J := A.sourceProgram seed split places F G Z
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).frames x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.volumeDescent seed split places scale F G Δ H₀ quotient E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f Z J T S arith hd clock h ht ha v card
  exact dimension_of_isometry A seed split places scale F G Δ H₀ quotient E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (isometry_of_volume_descent J seed split places scale Δ F G H₀ quotient E x D a k (two*ρ+one) v) card

#print axioms dimension_of_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
