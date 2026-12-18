import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldPrime
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitGreenDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenStaircase

/-! Bound the identity coefficient of each tuple from its
degree. The only character input is G ≤ t U F, where t
is the degree, U the staircase and F the diagonal count. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lower (V U F G a w t : PTm n) (hg : Γ ⊢[PRAAx] le one G)
    (hv : Γ ⊢[PRAAx] U*U*F ≐ V) (vol : Γ ⊢[PRAAx] le (V*w) (G*a))
    (h : Γ ⊢[PRAAx] le G (t*U*F)) :
    Γ ⊢[PRAAx] le (G*w) (t*t*(a*F)) := by
  ipra_rw [← hv] at vol
  refine Common.mul_cancel_le hg ?_
  ipra_le 𝔞 w*(𝔞 G+𝔞 t*𝔞 U*𝔞 F)*sl h + 𝔞 t*𝔞 t*𝔞 F*sl vol

theorem weight (p r k s t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    (Γ ⊢[PRAAx] le G (t*pw (staircase p N) s*pw B s)) →
    (Γ ⊢[PRAAx] le (G*pw (monus p N) s) (t*t*pw (p*B) s)) := by
  intro N B G h
  have f : Γ ⊢[PRAAx] SpreadSingular.field p N :=
    .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  ipra_rw [pw_mul_bases]
  exact lower _ _ _ _ _ _ _ (SpreadSingular.nonempty p N s f)
    (matrix_volume _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) (density _ _ _ _ hp.andE₁ hn hs) h

#print axioms weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
