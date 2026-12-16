import IPRADerivations.Combinatorics.WeightedTests.SpreadPairAllowance
import IPRADerivations.Combinatorics.WeightedTests.SpreadFiberFamily

/-! # Compute the cleared weights of a finite family

For each input record a divisor d, gain e/R and moment u/(v L)
where P/L is the count scale.
One product of the factors v P d e clears all weights. Each
weight uses the complementary product omitting its own factor. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

structure Rates where
  d : PTm 2
  e : PTm 2
  R : PTm 2
  u : PTm 2
  v : PTm 2

namespace Rates

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {i N : PTm n}

def factors (r : Rates) : PTm 2 :=
  let x := sndT (var 1)
  costFactor (inst2 r.v (var 0) x) (fstT (var 1)) (inst2 r.d (var 0) x) (inst2 r.e (var 0) x)

def data (N P Q t x : PTm n) := pairT (pairT N (pairT P x)) (pairT Q t)

def weights (r : Rates) : PTm 2 :=
  let v := fstT (var 1)
  let x := sndT (sndT v)
  let h := sndT (var 1)
  allowance (inst2 (reciprocal r.factors) (var 0) v) (fstT h)
    (inst2 r.R (var 0) x) (sndT h) (inst2 r.u (var 0) x)

def multiplier (r : Rates) (N P x : PTm n) := denominator r.factors N (pairT P x)

def other (r : Rates) (i N P x : PTm n) :=
  inst2 (reciprocal r.factors) i (pairT N (pairT P x))

ipra_subst data
ipra_subst multiplier
ipra_subst other

theorem factors_at (r : Rates) (i P x : PTm n) :
    Γ ⊢[PRAAx] inst2 r.factors i (pairT P x) ≐
      costFactor (inst2 r.v i x) P (inst2 r.d i x) (inst2 r.e i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT P x] r.factors ≐ _
  simp only [factors,subst_costFactor,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_costFactor,subst_inst2]

theorem clear (r : Rates) (P x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] r.multiplier N P x ≐
      costFactor (inst2 r.v i x) P (inst2 r.d i x) (inst2 r.e i x) * r.other i N P x :=
  (reciprocal_mul r.factors (pairT P x) hi).eqTrans (congrMul (r.factors_at _ _ _) (.eqRefl _))

theorem weights_at (r : Rates) (i N P Q t x : PTm n) :
    Γ ⊢[PRAAx] inst2 r.weights i (data N P Q t x) ≐
      allowance (r.other i N P x) Q (inst2 r.R i x) t (inst2 r.u i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data N P Q t x] r.weights ≐ _
  simp only [weights,subst_allowance,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data other
  ipra_pair_simp using [subst_allowance,subst_inst2]

def family (r : Rates) (tag out : PTm 2) (N J P L Q t x : PTm n) : Family n where
  tag := tag
  out := out
  weight := r.weights
  divisor := r.d
  input := N
  labels := J
  size := P
  normalizer := L
  factor := r.multiplier N P x
  tagArg := x
  outArg := x
  weightArg := data N P Q t x
  divisorArg := x

#print axioms clear
#print axioms weights_at

end Rates
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
