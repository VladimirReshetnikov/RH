import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ConstructiveChineseRemainder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComponents
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Foundations.SingleResidueSum

/-! # Simultaneous prime-power lifts

A program f supplies one integer per rational prime. For each p ≤ K,
lift its value modulo the p-part of K with zero residue modulo the
complement. Sum the lifts and reduce once modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open Valuation (isP isP_of_prime prime_of_isP isP_01)
open LeanProofs.IPRA.Foundations.SingleIndexSums (rem_sum_supported_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def piece (p K r : PTm n) := isP p * crtSolve (primePart p K) (quo K (primePart p K)) r zero

def summand (f : PTm 2) : PTm 2 :=
  piece (var 0) (fstT (var 1)) (inst2 f (var 0) (sndT (var 1)))

def patch (f : PTm 2) (K x : PTm n) :=
  rem (ap2 (sumF (summand f)) (succ K) (pairT K x)) K

ipra_subst piece [FactorVector.subst_isP,subst_crtSolve,subst_primePart,quo,subst_ap2]
ipra_subst patch [rem,subst_ap2,subst_pairT]

theorem summand_at (f : PTm 2) (p K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (summand f) p (pairT K x) ≐ piece p K (inst2 f p x) := by
  unfold summand
  rw [show inst2 _ p _ = _ from subst_piece ![p,pairT K x] _ _ _]
  simp only [Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    subst_fstT,subst_sndT,subst_inst2]
  ipra_rw [fst_pair,snd_pair] using [subst_piece,subst_inst2]

theorem piece_at (p K r : PTm n) (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (piece p K r) (primePart p K) ≐ rem r (primePart p K) := by
  have c := crtSolve_of_coprime (r := r) (s := zero)
    (part_positive p K hp) (complement_positive p K hk hp) (part_coprime p K hk hp)
  exact (rem_of_eq ((congrMul (isP_of_prime hp) (.eqRefl _)).eqTrans (one_mul _))).eqTrans c.andE₂.andE₁

theorem piece_off (p q K r : PTm n) (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p)
    (hne : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] dvd (primePart p K) (piece q K r) := by
  ipra_rcases isP_01 q as z | u with [hk,hp,hne]
  · exact dvd_congr ((congrMul z (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (rem_zero _)
  · have hq := prime_of_isP u
    have c := crtSolve_of_coprime (r := r) (s := zero)
      (part_positive q K hq) (complement_positive q K hk hq) (part_coprime q K hk hq)
    exact dvd_congr ((congrMul u (.eqRefl _)).eqTrans (one_mul _)).eqSymm
      ((rem_congr_of_dvd (part_other p q K hp hq hne) c.andE₂.andE₂).eqTrans (rem_zero _))

theorem patch_lt (f : PTm 2) (K x : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lt (patch f K x) K :=
  (div_mod_at (Common.pos_of_one_le hk)).andE₂

theorem patch_at (f : PTm 2) (K x p : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] rem (patch f K x) (primePart p K) ≐ rem (inst2 f p x) (primePart p K) := by
  refine (rem_rem_of_dvd (part_dvd p K)).eqTrans (Prf.eqTrans
    (rem_sum_supported_at (summand f) (Common.pos_of_one_le (part_positive p K hp)) hlt ?_)
    ((rem_of_eq (summand_at f p K x)).eqTrans (piece_at p K _ hk hp)))
  ipra_enter [_hi,hne] with [hk,hp] using [subst_primePart,subst_pairT,Fermat.subst_prime]
  exact dvd_congr (summand_at f _ _ _).eqSymm (piece_off _ _ _ _ hk hp hne)

#print axioms subst_piece
#print axioms subst_patch
#print axioms summand_at
#print axioms piece_at
#print axioms piece_off
#print axioms patch_lt
#print axioms patch_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
