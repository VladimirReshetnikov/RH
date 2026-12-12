import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMembershipGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborModularDescent

/-! Carry the two computed preimages through every descending
rank. The modular hypotheses are now membership of the forward
map and the lifts in the reverse lattice, and the signed residue
tests of the dual trace rows. The raw marked splits, frame data,
square-shell counts and endpoint inequalities remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def membershipDescent (A : Program) (seed split scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 split z
    let B := (A.installTurns seed F G E).descend seed
    Primes.prime p ⋏ le (succ (num 4*Syn.shift f)) p ⋏
      A.membershipAt seed F G E p i (Syn.shift f) (inst1 scale z) (Syn.shift x) ⋏
      B.install.shell p i (Syn.shift f) (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem modular_of_membership (A : Program) (seed split places scale : PTm 1) (F G : PTm 2) (E : PTm 1)
    (x D f a k s : PTm n) :
    let J := ((A.withReaders split).chartsFor split).labeled seed split places
    (Γ ⊢[PRAAx] J.membershipDescent seed split scale F G E x D f a k s) →
    (Γ ⊢[PRAAx] J.modularDescent seed split scale F G E x D f a k s) := by
  intro J g
  ipra_enter [hi]
  ipra_obtain ⟨hp,room,h,shell⟩ := g.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI
    (images_of_membership A seed split places F G E _ _ _ _ hp h) shell))

theorem dimension_of_membership (A : Program) (seed split places scale : PTm 1)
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
    (Γ ⊢[PRAAx] J.membershipDescent seed split scale F G E x D f a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_images (A.withReaders split) seed split places scale F G E
    R d L b q r N k ρ w u H P Q B C x D W a arith hd clock h ht ha
    (modular_of_membership A seed split places scale F G E x D f a k (two*ρ+one) v) card

#print axioms dimension_of_membership

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
