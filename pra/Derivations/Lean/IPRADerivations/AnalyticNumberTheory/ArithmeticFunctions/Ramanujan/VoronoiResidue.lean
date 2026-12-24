import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSums
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NaturalAffinePermutation
import IPRADerivations.Combinatorics.NewtonBernoulliCoefficient
import IPRADerivations.Core.BindTactic

/-! # Voronoi congruence in one residue class

Reindex only the upper digit modulo m. This leaves a common factor m
on both sides of the cleared equality. Cancelling it in the integers
produces an explicit witness before any evaluation by a character. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (parameters subst_parameters powerBody power_at powerSum powerSum_expansion
    beta remainder subst_remainder)
open LeanProofs.IPRA.Foundations.NaturalParameterSum (pack data read subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c a : PTm n}

private theorem shifted_at (N m c e a i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pack shiftedBody) i (data N m c e a) ≐ shifted N m c e a i := by
  simpa only [shiftedBody,subst_shifted,Syn.subst_var,Matrix.cons_val] using
    read (Γ := Γ) shiftedBody N m c e a i

theorem permute (N e a : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] powerSum N (succ e) a m ≐ shiftedSum N m c e a m := by
  refine NaturalAffinePermutation.sum_eq_of_affine powerBody (pack shiftedBody) m (quo (a*c) N) c
    (parameters zero N (succ e) a) (data N m c e a) hm unit ?_
  ipra_bind i _hi shifting [N,m,c,e,a] using [subst_data,subst_parameters,quo,subst_ap2]
  exact (power_at N' (succ e') a' (LiftedResidue.position N' m' c' a' i)).eqTrans
    (shifted_at N' m' c' e' a' i).eqSymm

def difference (c e : PTm n) := monus (pw c (succ e)) one
ipra_subst difference [pw,subst_ap2]

theorem balance (e : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) (pos : Γ ⊢[PRAAx] le one c)
    (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] difference c e * powerSum N (succ e) a m + (m*m)*(N*N)*quadraticSum N m c e a m ≐
      m*(succ e*N*pw c e)*linearSum N m c e a m := by
  ipra_lc [difference] natEq (sum_rows e m ha hm hc) - natEq (permute N e a hm unit) -
    𝔞 (powerSum N (succ e) a m) * natEq (eq_add_of_le (pw_one_le pos (succ e)))

def witness (N m c e a : PTm n) :=
  ZT.ofNat (difference c e) * remainder N (succ e) a m +
    ZT.ofNat (fact (succ (succ e)) * (N*N) * quadraticSum N m c e a m)
ipra_subst witness [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat,subst_difference,
  subst_remainder,fact,subst_ap2,subst_quadraticSum]

theorem congruence (e : PTm n) (ha : Γ ⊢[PRAAx] lt a N) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N) (pos : Γ ⊢[PRAAx] le one c)
    (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat (fact (succ (succ e)) * succ e * N * pw c e * linearSum N m c e a m))
      (ZT.ofNat (difference c e) * beta N (succ e) a + ZT.ofNat m * witness N m c e a) := by
  apply zt_mul_eq_cancel_nat_left hm
  ipra_lc [witness,expansion]
    𝔞 (difference c e) * ZT.toZ_eq (powerSum_expansion (Γ := Γ) N (succ e) a m) -
    𝔞 (fact (succ (succ e))) * natEq (balance e ha hm hc pos unit)

#print axioms permute
#print axioms balance
#print axioms subst_witness
#print axioms congruence

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
