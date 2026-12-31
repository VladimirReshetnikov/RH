import IPRADerivations.Algebra.QuadraticPullbackMod
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerImage

/-! # Checking a scaled matrix congruence prime by prime

The two matrix programs and their inputs stay fixed across the prime
powers of K. The scale may share factors with K. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale liftZ liftQ)
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT (primePart subst_primePart detect_quadratic)
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledParts (A B : QBody) (e : ZT n) (K N x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    scaledCongr A B (liftZ e) (primePart (var 0) (Syn.shift K))
      (Syn.shift N) (Syn.shift x) (Syn.shift y))

ipra_subst scaledCongr [congr,scale,cell,val,subst_remainder,ZT.subst_mul,ZB.subst_val,
  subst_pairT,liftZ,ZT.subst_up_shift]
ipra_subst scaledParts [Fermat.subst_prime,subst_primePart,subst_scaledCongr,liftZ,ZT.subst_up_shift]

theorem scaledCongr_at (A B : QBody) (e : ZT n) (K N x y i j : PTm n)
    (h : Γ ⊢[PRAAx] scaledCongr A B e K N x y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] congr (A.cell i j x) (scale e (B.cell i j y)) K := by
  ipra_elim h at i with [hi] using [scaledCongr,congr,scale,cell,val,subst_remainder,
      ZT.subst_mul,ZB.subst_val,subst_pairT,liftZ,ZT.subst_up_shift,ZT.subst_inst_shift,Syn.subst_up_shift]
    at j with [hj] using [congr,scale,cell,val,subst_remainder,ZT.subst_mul,ZB.subst_val,subst_pairT,ZT.subst_inst_shift]

theorem scaled_of_parts (A B : QBody) (e : ZT n) (K N x y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] scaledParts A B e K N x y) :
    Γ ⊢[PRAAx] scaledCongr A B e K N x y := by
  unfold scaledCongr
  ipra_enter [hi,hj] with [hk,h] using [subst_scaledParts,liftZ]
  ipra_scope [i,j] sh Δ
  refine detect_quadratic (A.cell i j (sh x)) (scale (liftZ (liftZ e)) (B.cell i j (sh y))) _ hk ?_
  ipra_enter [hlt,hp] with [hi,hj,h] using
    [subst_scaledParts,liftQ,liftZ,scale,cell,val,ZT.subst_mul,ZB.subst_val,subst_pairT]
  ipra_specialize h at (var 0) as t with [hlt,hp] using
    [scaledParts,Fermat.subst_prime,subst_primePart,subst_scaledCongr,liftZ,ZT.subst_inst_shift]
  exact scaledCongr_at A B _ _ _ _ _ _ _ t hi hj

#print axioms subst_scaledCongr
#print axioms subst_scaledParts
#print axioms scaledCongr_at
#print axioms scaled_of_parts

end LeanProofs.IPRA.QBody
