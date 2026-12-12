import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselError

/-! Use the computed phases and source matrices at a split
prime. The projection coefficient and two size inequalities
remain. The Gram comparison is a separate test on these
same matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadClassPairing (coeff)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def level (U : PTm 2) (p r k s A m d W z : PTm n) :=
  let N := dimension r k
  splitLevel (action U) p N s (RegularFrame.ideal p N s A m) (packet r k d (precision p W) z)

theorem tests (U : PTm 2) (p r k s A m b M d W z : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m M) :
    let N := dimension r k
    let K := coefficient b
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] (level U p r k s A m d W z).tests b d) := by
  intro N K size places
  let u := packet r k d (precision p W) z
  let x := pairT K (RegularFrame.ideal p N s A m)
  have f : Γ ⊢[PRAAx] SpreadSingular.field p N :=
    .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have hg := SpreadSingular.nonempty p N s f
  have bound := rank p r k s A m b M hp hb hm hn e size places
  have central := level_central coeff p N s x d u f (RegularFrame.central _ _ _ _ _ _ _ _ f)
  exact .andI hg (.andI hg (.andI (RegularFrame.ideal_projection _ _ _ _ _)
    (.andI central (.andI (RegularFrame.price _ _ _ _ _ _ f bound.andE₂)
      (mass _ _ _ _ _ _ _ _ _ hp bound.andE₁ hd)))))

#print axioms tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
