import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRawStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDescendingDimension

/-! A descending dimension estimate from one split per raw mark.

The final table supplies every orientation together with its
inverse and its reference basis. The independent geometric inputs
are the lattice candidates and their frames, the split data and
modular tests in each row, and the lower estimates on the square
shells. Endpoint cardinalities retain the one-sided interpretation
of `dimension_of_descent`. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawDescent (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.splitsAt seed F G E p i (Syn.shift f) (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

variable {A : Program} {seed split scale E : PTm 1} {F G : PTm 2} {x D f a k s : PTm n}

theorem raw_descent (h : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] lt (k+s) (inst1 A.height x))
    (v : Γ ⊢[PRAAx] A.rawDescent seed split scale F G E x D f a k s) :
    Γ ⊢[PRAAx] ((A.installTurns seed F G E).descend seed).descent split x D f a k s := by
  ipra_enter [hi] with [h,ht] using [subst_frames,subst_inst1]
  ipra_obtain ⟨hp,room,g,r⟩ := v.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (maps_of_splits h (by ipra_le sl ht + sl hi) hp g) r))

theorem dimension_of_splits (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (R d L b q r N k f ρ w u H P Q B C x D W a : PTm n)
    (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hd : Γ ⊢[PRAAx] le one D)
    (clock : Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ)))
    (h : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] inst1 A.height x ≐ succ (k+(two*ρ+one)))
    (ha : Γ ⊢[PRAAx] le one (inst1 seed x))
    (v : Γ ⊢[PRAAx] A.rawDescent seed split scale F G E x D f a k (two*ρ+one)) :
    let T := (A.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro T S card
  have hi : Γ ⊢[PRAAx] lt (k+(two*ρ+one)) (inst1 A.height x) :=
    le_congr (.eqRefl _) ht.eqSymm (le_refl _)
  have g : Γ ⊢[PRAAx] ((A.installTurns seed F G E).sized seed).frames x := by
    unfold installTurns
    rw [sized_maps]
    exact h
  exact dimension_of_descent (A.installTurns seed F G E) seed split
    R d L b q r N k f ρ w u H P Q B C x D W a arith hd clock g ht ha (raw_descent h hi v) card

#print axioms dimension_of_splits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
