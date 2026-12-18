import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.TupleCoverage

/-! # Weighted coverage for words with a marked letter

Give every allowed letter lower weight w/D. An upper bound on the
number of excluded letters and a lower bound on the number of marked
letters then suffice to bound the total discarded weight. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Analysis.TupleCoverage

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem good_mass (p D w a c j E s : PTm n)
    (upper : Γ ⊢[PRAAx] le (a*w) D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*(a*w)+E*D))
    (cover : Γ ⊢[PRAAx] le (pw a s) (j+pw c s)) :
    Γ ⊢[PRAAx] le (p*pw D s) (p*(j*pw w s)+p*pw (c*w) s+s*E*pw D s) := by
  have h := shortfall p D (a*w) E s upper lower
  ipra_rw [pw_mul_bases] at h
  ipra_rw [pw_mul_bases]
  ipra_le sl h + 𝔞 p*𝔞 (pw w s)*sl cover

theorem share (p D G R K w a c j E s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one D)
    (upper : Γ ⊢[PRAAx] le (a*w) D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*(a*w)+E*D))
    (cover : Γ ⊢[PRAAx] le (pw a s) (j+pw c s))
    (mass : Γ ⊢[PRAAx] le (R*pw D s+G*(j*pw w s)) (G*pw D s))
    (rare : Γ ⊢[PRAAx] le (K*K*pw (c*w) s) (pw D s))
    (level : Γ ⊢[PRAAx] le (K*K*s*E) p) :
    Γ ⊢[PRAAx] le (K*K*R) (G*two) := by
  have h := good_mass _ _ _ _ _ _ _ _ upper lower cover
  refine Common.mul_cancel_le hp (Common.mul_cancel_le (pw_one_le hd s) ?_)
  ipra_le 𝔞 p*𝔞 K*𝔞 K*sl mass + 𝔞 G*𝔞 K*𝔞 K*sl h +
    𝔞 p*𝔞 G*sl rare + 𝔞 G*𝔞 (pw D s)*sl level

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

#print axioms good_mass
#print axioms share
#print axioms allowed
#print axioms labels_bound

end LeanProofs.IPRA.Analysis.TupleCoverage
