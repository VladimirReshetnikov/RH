import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurGridCost

/-! # Local coefficient prices for two normalized cutoffs

Only the denominators of the two frames containing the term occur
in the input. The two global common denominators are introduced
by the exact share identities and cancel in the final budget. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N i m f R D A B U V T : PTm n}

open LeanProofs.IPRA.Foundations.Grid (weight)

namespace Direction

def divisor (s : Direction n) (i N : PTm n) :=
  groupAmount s.tag s.addr s.frame s.cutoff i N s.z s.a s.h s.v

def value (s : Direction n) (i f : PTm n) :=
  inst2 (weight s.kernel) (inst2 s.addr i s.a) (pairT f (pairT s.m s.q))*inst2 s.cutoff i s.v

theorem exact_value (s : Direction n) (f : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] s.divisor i N*inst2 s.body i (s.args N f) ≐ s.den N*s.value i f :=
  (share_exact _ _ _ _ _ _ _ _ _ _ hi).eqTrans (mul_assoc _ _ _)

private theorem clear {p q x y u v a b : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (ex : Γ ⊢[PRAAx] p*x ≐ a*u) (ey : Γ ⊢[PRAAx] q*y ≐ b*v)
    (h : Γ ⊢[PRAAx] le (p*q*D*A) (u*v*R*B)) :
    Γ ⊢[PRAAx] le (a*b*D*A) (x*y*R*B) := by
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hp hq)
  refine le_congr (by ipra_ring) ?_ (mul_le_mul_left (a*b) h)
  refine Prf.eqTrans (t := p*x*(q*y)*R*B) ?_ (by ipra_ring)
  ipra_rw [ex,ey]
  ipra_ring

theorem price (s t : Direction n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] le (s.divisor i N*t.divisor i N*D*A) (s.value i f*t.value i f*R*B)) :
    Γ ⊢[PRAAx] le (s.den N*t.den N*D*A)
      (inst2 s.body i (s.args N f)*inst2 t.body i (t.args N f)*R*B) :=
  clear (one_le_positive _) (one_le_positive _) (s.exact_value _ hi) (t.exact_value _ hi) h

theorem scale (s t : Direction n) (N : PTm n)
    (h : Γ ⊢[PRAAx] le (U*V*(R*m)) (T*D)) :
    Γ ⊢[PRAAx] le (s.den N*U*(t.den N*V)*(R*m)) (T*(s.den N*t.den N*D)) :=
  le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (s.den N*t.den N) h)

#print axioms price
#print axioms scale

end Direction
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
