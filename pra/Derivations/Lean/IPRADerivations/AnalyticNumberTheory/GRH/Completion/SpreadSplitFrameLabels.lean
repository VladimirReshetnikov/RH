import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameDecay

/-! Convert unweighted polynomial counts into a rank bound.
The lower weight per label is (p-N)/p^(N+1). The loss from
this weight adds N to the exclusion count. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

theorem allowed (p N M a B w : PTm n)
    (hw : Γ ⊢[PRAAx] w+N ≐ p)
    (upper : Γ ⊢[PRAAx] le a B)
    (loss : Γ ⊢[PRAAx] le (p*B) (p*a+(one+M+N)*B)) :
    Γ ⊢[PRAAx] le (p*(p*B)) (p*(a*w)+(one+M+two*N)*(p*B)) := by
  ipra_rw [hw.eqSymm] at loss
  ipra_rw [hw.eqSymm]
  ipra_le (𝔞 w+𝔞 N)*(sl loss+𝔞 N*sl upper)

theorem labels_bound (p N M a c j G R K t u s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le N p)
    (ht : Γ ⊢[PRAAx] le one t) :
    let B := pw p N
    let w := monus p N
    let D := p*B
    (Γ ⊢[PRAAx] le a B) → (Γ ⊢[PRAAx] le c B) →
    (Γ ⊢[PRAAx] le (p*B) (p*a+(one+M+N)*B)) →
    (Γ ⊢[PRAAx] le (t*c+B) (t*B)) →
    (Γ ⊢[PRAAx] le (pw a s) (j+pw c s)) →
    (Γ ⊢[PRAAx] le (R*pw D s+G*(j*pw w s)) (G*pw D s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (K*K) (pw two u)) → (Γ ⊢[PRAAx] le (t*u) s) →
    (Γ ⊢[PRAAx] le (K*K*R) (G*two)) := by
  intro B w D ha hc loss gap cover mass level scale places
  have hw : Γ ⊢[PRAAx] w+N ≐ p := (add_comm _ _).eqTrans (eq_add_of_le hn).eqSymm
  have small : Γ ⊢[PRAAx] le w p := le_congr (.eqRefl _) hw (le_add_right _ _)
  have hd : Γ ⊢[PRAAx] le one D := by ipra_pos with [hp] using [D,B]
  have mul (x : PTm n) (hx : Γ ⊢[PRAAx] le x B) : Γ ⊢[PRAAx] le (x*w) D := by
    unfold D
    ipra_le 𝔞 x*sl small + 𝔞 p*sl hx
  refine share p D G R K w a c j _ s hp hd (mul _ ha) (allowed _ _ _ _ _ _ hw ha loss)
    cover mass (rare _ _ _ _ _ _ ht (mul _ hc) ?_ scale places) level
  unfold D
  ipra_le 𝔞 p*sl gap + 𝔞 t*𝔞 c*sl small

#print axioms allowed
#print axioms labels_bound

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
