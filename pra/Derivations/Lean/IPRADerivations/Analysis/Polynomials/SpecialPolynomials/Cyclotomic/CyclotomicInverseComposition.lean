import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameTests
import IPRADerivations.Algebra.QuadraticFrameComposition

/-! # Composing two cyclotomic inverse tests

The tests on constant columns give a scaled inverse on every
power-basis row. For the nested product (R M) (N A) the two
scales multiply, even if they are nonunits modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (basisRow compose_inverse_entry mulArgs product selector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_target_row (R A : QBody) (a b e : ZT n) (P U V x K p s : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P))
    (hr : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p) :
    let z := pairT p (frameArgs P U V x)
    Γ ⊢[PRAAx] basisRow (target R) (target A) a b e K (U*phi P) (U*phi P) s s z z := by
  intro z
  have r := ZB.rowMajor_index U (phi P) s hs
  ipra_rw [r.andE₂.andE₂] using [QBody.subst_basisRow]
  exact inverse_target R A a b e P U V x K p _ _ hp hk r.andE₁ r.andE₂.andE₁ hr

theorem inverse_pair_entry (R M N A : QBody) (a b e f : ZT n) (P U V x K p s t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (hs : Γ ⊢[PRAAx] lt s (U*phi P)) (ht : Γ ⊢[PRAAx] lt t (U*phi P))
    (hr : Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K p)
    (hm : Γ ⊢[PRAAx] inverseColumns M N a b f P U V x K p) :
    let z := pairT p (frameArgs P U V x)
    let w := mulArgs a b (U*phi P) z z
    Γ ⊢[PRAAx] QBody.congr (product ((target R).mul (target M)) ((target N).mul (target A))
      a b (U*phi P) s t w w) (selector (e*f) s t) K := by
  intro z w
  refine compose_inverse_entry (target R) (target M) (target N) (target A)
    a b e f K (U*phi P) s t z z z z hk ht (inverse_target_row R A a b e P U V x K p s hp hk hs hr) ?_
  ipra_enter [hi] with [hp,hk,hm] using [z,frameArgs,phi,subst_pairT,subst_inverseColumns]
  exact inverse_target_row M N _ _ _ _ _ _ _ _ _ _ hp hk hi hm

#print axioms inverse_target_row
#print axioms inverse_pair_entry

end LeanProofs.IPRA.Analysis.CyclotomicFrame
