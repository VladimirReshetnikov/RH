import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussCorrelation

/-! Separate stationary shifts from the uniform approximation
error. With N residues and weights on scale W, a stationary shift
can consume N W². The sum of the stationary flags and the error
allowance each consume at most half of the squared budget. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

private def charges (E : PTm 2) : PTm 2 :=
  fstT (var 1)*inst2 E (var 0) (sndT (sndT (var 1)))+fstT (sndT (var 1))

private theorem charges_at (E : PTm 2) (i U V y : PTm n) :
    Γ ⊢[PRAAx] inst2 (charges E) i (pairT U (pairT V y)) ≐ U*inst2 E i y+V := by
  ipra_eval [charges]
  exact congrAdd (congrMul (.eqRefl _) (congrInst2 E (.eqRefl _)
    ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))) (.eqRefl _)

private theorem charges_sum (E : PTm 2) (N U V y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (charges E)) N (pairT U (pairT V y)) ≐
      U*ap2 (sumF E) N y+N*V := by
  ipra_binduct N
  · ipra_rw* [sum_zero]
    ipra_ring
  · ipra_step [ih]
    ipra_rw [sum_succ',sum_succ',charges_at,ih]
    ipra_ring

def derivative (T E : PTm 2) (Z : Panel) (N x W δ : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 (diagonal T Z) (var 0) (pairT (Syn.shift N) (Syn.shift x)))
      (inst2 (off T Z) (var 0) (pairT (Syn.shift N) (Syn.shift x))+
        Syn.shift N*Syn.shift W*Syn.shift W*inst2 E (var 0) (Syn.shift x)+Syn.shift δ))

ipra_subst derivative [Syn.subst_shift,Syn.shift_subst]

theorem budget (N W δ C b : PTm n)
    (rare : Γ ⊢[PRAAx] le (two*C*C*b) N)
    (accuracy : Γ ⊢[PRAAx] le (two*C*C*δ) (N*W*W)) :
    Γ ⊢[PRAAx] le ((C*C*(N*W*W))*b+N*(C*C*δ)) ((N*W)*(N*W)) := by
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le 𝔞 N*𝔞 W*𝔞 W*sl rare + 𝔞 N*sl accuracy

private theorem scale (a b e N W δ C : PTm n)
    (h : Γ ⊢[PRAAx] le a (b+N*W*W*e+δ)) :
    Γ ⊢[PRAAx] le (C*C*a) (C*C*b+one*((C*C*(N*W*W))*e+C*C*δ)) := by
  ipra_le 𝔞 C*𝔞 C*sl h

theorem stationary (T V E : PTm 2) (Z : Panel) (N x W δ C : PTm n)
    (h : Γ ⊢[PRAAx] translations T V N x)
    (shifts : Γ ⊢[PRAAx] derivative T E Z N x W δ)
    (rare : Γ ⊢[PRAAx] le (two*C*C*ap2 (sumF E) N x) N)
    (accuracy : Γ ⊢[PRAAx] le (two*C*C*δ) (N*W*W)) :
    Γ ⊢[PRAAx] le (C*loss Z N x) (N*W) := by
  refine bound T V (charges E) Z N x C (N*W) (pairT (C*C*(N*W*W)) (pairT (C*C*δ) x)) h ?_
    (le_congr (charges_sum _ _ _ _ _).eqSymm (.eqRefl _) (budget _ _ _ _ _ rare accuracy))
  ipra_enter [hi]
  have b := scale _ _ _ _ _ _ (Syn.shift C) (shifts.allOpen.wk.impE hi)
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
    (charges_at E (var 0) (Syn.shift C*Syn.shift C*(Syn.shift N*Syn.shift W*Syn.shift W))
      (Syn.shift C*Syn.shift C*Syn.shift δ) (Syn.shift x)).eqSymm)) b

#print axioms stationary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
