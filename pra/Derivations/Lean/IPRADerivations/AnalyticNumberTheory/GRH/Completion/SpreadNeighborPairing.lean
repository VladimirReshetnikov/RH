import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCongruence

/-! Split trace pairing modulo p², summed over the f split places.
Two reverse columns satisfying the congruence tests pair to zero.
This includes the order-p and zero cases of the reverse row. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPairing

open_ipra
open SpreadNeighborCongruence (Split accepts subst_accepts place)
open SpreadNeighborKernel (dot subst_dot)
open SpreadNeighborSplit (isotropic from_dual)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (D : Split) (i l z w : PTm n) :=
  dot D.second D.first i (pairT l z) (pairT l w) + dot D.second D.first i (pairT l w) (pairT l z)

def body (D : Split) : PTm 2 :=
  term D (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def pairing (D : Split) (i f z w : PTm n) :=
  ap2 (sumF (body D)) f (pairT i (pairT z w))

ipra_subst term [subst_dot]
ipra_subst pairing

theorem body_at (D : Split) (i l z w : PTm n) :
    Γ ⊢[PRAAx] inst2 (body D) l (pairT i (pairT z w)) ≐ term D i l z w := by
  ipra_eval [body,subst_term]

variable {D : Split} {p i l f x z w : PTm n}

theorem orthogonal (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] place D p i l x z) (b : Γ ⊢[PRAAx] place D p i l x w) :
    Γ ⊢[PRAAx] rem (term D i l z w) (p*p) ≐ zero := by
  have u := from_dual _ _ _ _ _ _ _ _ hp a
  have v := from_dual _ _ _ _ _ _ _ _ hp b
  have e := isotropic _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ u v
  refine (rem_add_congr (Common.pos_of_two_le (two_square hp.andE₁))
    (e.andE₁.eqTrans (rem_zero _).eqSymm) (e.andE₂.eqTrans (rem_zero _).eqSymm)).eqTrans ?_
  ipra_rw [zero_add,rem_zero]

theorem vanishes (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] accepts D p i f x z) (b : Γ ⊢[PRAAx] accepts D p i f x w) :
    Γ ⊢[PRAAx] rem (pairing D i f z w) (p*p) ≐ zero := by
  have e : Γ ⊢[PRAAx] ap2 (sumF zero) f zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [hl]
    simp only [inst2,ConciseIPRA.PTm.subst_zero]
    exact .eqRefl _
  refine (rem_sum_congr (body D) zero _ zero f (Common.pos_of_two_le (two_square hp.andE₁))
    ?_).eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_zero _))
  ipra_enter [hl] with [hp] using [Fermat.subst_prime]
  ipra_rw [body_at]
  simp only [inst2,ConciseIPRA.PTm.subst_zero]
  exact (orthogonal hp (a.allOpen.wk.impE hl) (b.allOpen.wk.impE hl)).eqTrans (rem_zero _).eqSymm

#print axioms vanishes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPairing
