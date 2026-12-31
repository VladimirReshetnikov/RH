import IPRADerivations.Algebra.QuadraticAdjointCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticMatrixCRT

/-! # Assembling a quadratic matrix from its prime components

Patch both integer coordinates entry by entry. A scaled Gram
identity for the local matrices gives the same identity for the
patched matrix at the full modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ subst_args)
open LeanProofs.IPRA.AnalyticNumberTheory
open ModularArithmetic.PrimePowerCRT
  (patchMatrix matrix_at detect_quadratic primePart subst_primePart part_positive)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def patch (U : QBody) : QBody := ⟨patchMatrix U.re,patchMatrix U.im⟩

theorem patch_cell (F : QBody) (K x p i j : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] congr ((patch F).cell i j (pairT K x)) (F.cell i j (pairT p x)) (primePart p K) :=
  .andI (matrix_at F.re K x p i j hk hp hlt) (matrix_at F.im K x p i j hk hp hlt)

theorem congr_patch (F : QBody) (u : QT n) (K x i j : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
      congr (liftQ u) (F.cell (Syn.shift i) (Syn.shift j) (pairT (var 0) (Syn.shift x)))
        (primePart (var 0) (Syn.shift K)))) :
    Γ ⊢[PRAAx] congr u ((patch F).cell i j (pairT K x)) K := by
  refine detect_quadratic u ((patch F).cell i j (pairT K x)) K hk ?_
  ipra_enter [hlt,hp] with [hk] using [liftQ,liftZ,cell,val,ZB.subst_val,subst_pairT]
  ipra_scope p sh Δ
  exact congr_trans (h.allImpOpen.wk.impE hp)
    (congr_symm (patch_cell F (sh K) (sh x) p (sh i) (sh j) hk hp hlt))

theorem patch_column (U : QBody) (M K x p j : PTm n) (hk : Γ ⊢[PRAAx] le one K)
    (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K)) :
    Γ ⊢[PRAAx] columnMod (patch U) U (primePart p K) M j (pairT K x) (pairT p x) := by
  unfold columnMod
  ipra_enter [_hi] with [hk,hp,hlt] using [subst_primePart,subst_pairT,Fermat.subst_prime]
  exact patch_cell U _ _ _ _ _ hk hp hlt

theorem patch_component (U G H : QBody) (a b e : ZT n) (K M N x g h p : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] prime p) (hlt : Γ ⊢[PRAAx] lt p (succ K))
    (test : Γ ⊢[PRAAx] scaledCongr (pullback U G) H e (primePart p K) N
      (pullbackArgs a b M (pairT p x) g) h) :
    Γ ⊢[PRAAx] scaledCongr (pullback (patch U) G) H e (primePart p K) N
      (pullbackArgs a b M (pairT K x) g) h := by
  unfold scaledCongr
  ipra_enter [hi,hj] with [hk,hp,hlt,test] using
    [subst_pullbackArgs,subst_pairT,subst_primePart,Fermat.subst_prime,subst_scaledCongr]
  refine congr_trans ?_ (scaledCongr_at _ _ _ _ _ _ _ _ _ test hi hj)
  exact pullback_entry_mod _ _ _ _ _ _ _ _ _ _ _ _ (part_positive _ _ hp)
    (patch_column U _ _ _ _ _ hk hp hlt) (patch_column U _ _ _ _ _ hk hp hlt)

def localPullbacks (U G H : QBody) (a b e : ZT n) (K M N x g h : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    scaledCongr (pullback U G) H (liftZ e) (primePart (var 0) (Syn.shift K)) (Syn.shift N)
      (pullbackArgs (liftZ a) (liftZ b) (Syn.shift M) (pairT (var 0) (Syn.shift x)) (Syn.shift g))
      (Syn.shift h))

theorem patch_pullback (U G H : QBody) (a b e : ZT n) (K M N x g h : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (tests : Γ ⊢[PRAAx] localPullbacks U G H a b e K M N x g h) :
    Γ ⊢[PRAAx] scaledCongr (pullback (patch U) G) H e K N (pullbackArgs a b M (pairT K x) g) h := by
  refine scaled_of_parts _ _ _ _ _ _ _ hk ?_
  unfold scaledParts
  ipra_enter [hl,hp] with [hk] using [subst_pullbackArgs,subst_pairT]
  exact patch_component U G H _ _ _ _ _ _ _ _ _ _ hk hp hl (.impE tests.allImpOpen.wk hp)

#print axioms patch_cell
#print axioms congr_patch
#print axioms patch_column
#print axioms patch_component
#print axioms patch_pullback

end LeanProofs.IPRA.QBody
