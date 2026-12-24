import IPRADerivations.Combinatorics.NewtonBernoulliCoefficient
import IPRADerivations.Combinatorics.NewtonBernoulliDistributionSum

/-! # Adding the coefficients over a family of residue classes

At each lift a+jN use the same step hN and the same length m.
The expansion is additive in both the coefficient and the remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion subst_expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def liftBody : ZT 5 :=
  beta (var 1) (var 2) (var 3 + var 0 * var 4)

def lifts (M k a N j : PTm n) := SignedParameterSum.sum liftBody M k a N j
ipra_subst lifts [SignedParameterSum.subst_sum]

theorem lifts_zero (M k a N : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (lifts M k a N zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial _ _ _ _ _

theorem lifts_succ (M k a N j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (lifts M k a N (succ j)) (lifts M k a N j + beta M k (a+j*N)) := by
  simpa only [lifts,liftBody,subst_beta,PTm.subst_add,PTm.subst_mul,Syn.subst_var,Matrix.cons_val] using
    SignedParameterSum.step (Γ := Γ) liftBody M k a N j

private def tailsBody : ZT 5 :=
  remainder (var 1) (var 2) (var 3 + var 0 * fstT (var 4)) (sndT (var 4))

def tails (M k a N m j : PTm n) := SignedParameterSum.sum tailsBody M k a (pairT N m) j
ipra_subst tails [SignedParameterSum.subst_sum]

theorem tails_zero (M k a N m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tails M k a N m zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial _ _ _ _ _

theorem tails_succ (M k a N m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (tails M k a N m (succ j))
      (tails M k a N m j + remainder M k (a+j*N) m) := by
  have t := SignedParameterSum.step (Γ := Γ) tailsBody M k a (pairT N m) j
  simp only [tailsBody,subst_remainder,PTm.subst_add,PTm.subst_mul,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val] at t
  ipra_rw [fst_pair N m,snd_pair N m] at t using [ZT.subst_eq,ZT.subst_add,
    SignedParameterSum.subst_sum,subst_remainder]
  exact t

private def block (N k a h m j : PTm n) :=
  ap2 (sumF progressionBody) j (pairT (parameters N k a m) h)
ipra_subst block [subst_parameters]

private theorem block_succ (N k a h m j : PTm n) :
    Γ ⊢[PRAAx] block N k a h m (succ j) ≐ block N k a h m j + powerSum (h*N) k (a+j*N) m :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (progression_at N k a h m j))

private theorem block_expansion (N k a h m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * block N k a h m j))
      (expansion m (lifts (h*N) k a N j) (tails (h*N) k a N m j)) := by
  ipra_induct j using [subst_block,subst_expansion,subst_lifts,subst_tails]
  · have e : Γ ⊢[PRAAx] block N k a h m zero ≐ zero := sum_zero _ _
    ipra_lc [expansion] 𝔞 (fact (succ k)) * natEq e -
      𝔞 m * ZT.toZ_eq (lifts_zero (Γ := Γ) (h*N) k a N) -
      𝔞 (m*m) * ZT.toZ_eq (tails_zero (Γ := Γ) (h*N) k a N m)
  ipra_step [ih] using [subst_block,subst_expansion,subst_lifts,subst_tails,fact,subst_ap2]
  exact add_lift _ _ _ _ _ _ ih
where
  add_lift {l : ℕ} {Δ : List (Fm PTm l)} (N k a h m j : PTm l)
      (ih : Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * block N k a h m j))
        (expansion m (lifts (h*N) k a N j) (tails (h*N) k a N m j))) :
      Δ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * block N k a h m (succ j)))
        (expansion m (lifts (h*N) k a N (succ j)) (tails (h*N) k a N m (succ j))) := by
    ipra_lc [expansion] 𝔞 (fact (succ k)) * natEq (block_succ (Γ := Δ) N k a h m j) +
      ZT.toZ_eq ih + ZT.toZ_eq (powerSum_expansion (Γ := Δ) (h*N) k (a+j*N) m) -
      𝔞 m * ZT.toZ_eq (lifts_succ (Γ := Δ) (h*N) k a N j) -
      𝔞 (m*m) * ZT.toZ_eq (tails_succ (Γ := Δ) (h*N) k a N m j)

theorem progression_expansion (N k a h m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ k) * progressionSum N k a h m))
      (expansion m (lifts (h*N) k a N h) (tails (h*N) k a N m h)) :=
  block_expansion N k a h m h

#print axioms lifts_zero
#print axioms lifts_succ
#print axioms tails_zero
#print axioms tails_succ
#print axioms progression_expansion

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
