import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerPatch
import IPRADerivations.Foundations.SignedActionCongruence

/-! # Patching signed rows at the prime powers of a modulus

Each prime supplies its own signed row. Patch their natural residue
digits one entry at a time to get a single row with entries in [0,K).
No length parameter is needed until comparing finite prefixes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT

open_ipra
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_congr remainder_nat remainder_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def digitBody (f : ZB) : PTm 4 :=
  remainder (f.val (var 2) (pairT (var 0) (var 3))) (primePart (var 0) (var 1))

def localDigit (f : ZB) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 2 (var 1))) (digitBody f)

theorem localDigit_at (f : ZB) (K x p j : PTm n) :
    Γ ⊢[PRAAx] inst2 (localDigit f) p (pairT K (pairT j x)) ≐
      remainder (f.val j (pairT p x)) (primePart p K) := by
  refine (subst_pairVector_eq (Γ := Γ) (k := 2) (digitBody f) p ![K,j,x]).eqTrans ?_
  rw [digitBody,subst_remainder,ZB.subst_val,subst_pairT,subst_primePart]
  exact .eqRefl _

def patched (f : ZB) : ZB :=
  ZB.bundle (k := 1) (ZT.ofNat
    (patch (localDigit f) (var 1) (pairT (var 1) (pairT (var 0) (var 2)))))

theorem patched_pos (f : ZB) (K x j : PTm n) :
    Γ ⊢[PRAAx] ((patched f).val j (pairT K x)).pos ≐
      patch (localDigit f) K (pairT K (pairT j x)) := by
  refine (subst_pairVector_eq (Γ := Γ) (k := 1)
    (patch (localDigit f) (var 1) (pairT (var 1) (pairT (var 0) (var 2)))) j ![K,x]).eqTrans ?_
  rw [subst_patch,subst_pairT,subst_pairT]
  exact .eqRefl _

theorem patched_neg (f : ZB) (K x j : PTm n) :
    Γ ⊢[PRAAx] ((patched f).val j (pairT K x)).neg ≐ zero := by
  simp only [patched,ZB.bundle,ZB.val,ZT.subst,ZT.ofNat,inst2,PTm.subst_zero]
  exact .eqRefl _

theorem patched_range (f : ZB) (K x j : PTm n) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] (((patched f).val j (pairT K x)).neg ≐ zero) ⋏
      lt ((patched f).val j (pairT K x)).pos K :=
  .andI (patched_neg f K x j)
    (lt_congr (patched_pos f K x j).eqSymm (.eqRefl K) (patch_lt _ _ _ hk))

theorem patched_at (f : ZB) (K x p j : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] remainder ((patched f).val j (pairT K x)) (primePart p K) ≐
      remainder (f.val j (pairT p x)) (primePart p K) := by
  have hm := part_positive p K hp
  have e : Γ ⊢[PRAAx] ZT.eq ((patched f).val j (pairT K x))
      (ZT.ofNat (patch (localDigit f) K (pairT K (pairT j x)))) :=
    ZT.eq_of_parts (patched_pos f K x j) (patched_neg f K x j)
  refine (remainder_congr hm e).eqTrans
    ((remainder_nat _ _ hm).eqTrans ((patch_at _ _ _ _ hk hp hlt).eqTrans ?_))
  exact (congrAp2 remF (localDigit_at f K x p j) (.eqRefl _)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le hm) (remainder_range _ _ hm)).andE₂

theorem patched_vector (f : ZB) (K x p W : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] ZB.sameMod (patched f) f W (pairT K x) (pairT p x) (primePart p K) := by
  unfold ZB.sameMod
  ipra_enter [_hj] with [hk,hp,hlt] using [Fermat.subst_prime,subst_pairT,subst_primePart]
  exact patched_at f _ _ _ _ hk hp hlt

#print axioms localDigit_at
#print axioms patched_pos
#print axioms patched_neg
#print axioms patched_range
#print axioms patched_at
#print axioms patched_vector

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PrimePowerCRT
