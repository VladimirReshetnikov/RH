import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameTests
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerImage

/-! # Testing a fixed polynomial frame at each prime power

The matrix parameter q stays fixed as the prime varies. Thus every
test compares the same two quadratic entries at all prime powers,
and Chinese remaindering gives their congruence modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftQ liftZ subst_args)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameTests inverseColumns inverse_column subst_inverseColumns target source frameArgs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (subst_remainder)
open LeanProofs.IPRA.QBody (product termArgs selector basisColumn)
open ModularArithmetic.PrimePowerCRT (primePart subst_primePart detect_quadratic)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fixedInverseParts (R A : QBody) (a b e : ZT n) (P U V x K q : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    inverseColumns R A (liftZ a) (liftZ b) (liftZ e) (Syn.shift P) (Syn.shift U)
      (Syn.shift V) (Syn.shift x) (primePart (var 0) (Syn.shift K)) (Syn.shift q))

ipra_subst fixedInverseParts [Fermat.subst_prime,subst_primePart,subst_inverseColumns,
  liftZ,ZT.subst_up_shift]

private theorem basis_at (R A : QBody) (a b e : ZT n) (K N j t y z r : PTm n)
    (c : Γ ⊢[PRAAx] basisColumn R A a b e K N j t y z)
    (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] QBody.congr (product R A a b N r j y z) (selector e t r) K := by
  ipra_elim c at r with [hr] using [basisColumn,QBody.congr,product,QBody.sum,
    termArgs,selector,subst_remainder,ZB.subst_sum,subst_args,subst_pairT,ZT.subst_mul,
    ZT.subst_ofNat,subst_eqb,liftZ,ZT.subst_inst_shift]

private theorem fixed_entry (R A : QBody) (a b e : ZT n) (P U V x K q j r : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] lt j U)
    (hr : Γ ⊢[PRAAx] lt r (U*phi P))
    (h : Γ ⊢[PRAAx] fixedInverseParts R A a b e P U V x K q) :
    Γ ⊢[PRAAx] QBody.congr (product (target R) (source A) a b (U*phi P) r j
      (pairT q (frameArgs P U V x)) (pairT q (frameArgs P V U x))) (selector e (j*phi P+zero) r) K := by
  refine detect_quadratic (product (target R) (source A) a b (U*phi P) r j
    (pairT q (frameArgs P U V x)) (pairT q (frameArgs P V U x))) (selector e (j*phi P+zero) r) K hk ?_
  ipra_enter [hlt,hp] with [hj,hr] using [liftQ,liftZ,product,QBody.sum,termArgs,selector,
    frameArgs,phi,ZB.subst_sum,subst_args,subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_eqb]
  have c := inverse_column R A _ _ _ _ _ _ _ _ _ _ (h.allImpOpen.wk.impE hp) hj
  exact basis_at _ _ _ _ _ _ _ _ _ _ _ _ c hr

theorem fixed_inverse (R A : QBody) (a b e : ZT n) (P U V x K q : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] fixedInverseParts R A a b e P U V x K q) :
    Γ ⊢[PRAAx] inverseColumns R A a b e P U V x K q := by
  unfold inverseColumns basisColumn
  ipra_enter [hj,hr] with [hk,h] using [subst_fixedInverseParts,frameArgs,phi,subst_pairT,liftZ]
  exact fixed_entry R A _ _ _ _ _ _ _ _ _ _ _ hk hj hr h

theorem fixed_tests (R A B D : QBody) (e f : ZT n) (T P U V x K q : PTm n)
    (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
      frameTests R A B D (liftZ e) (liftZ f) (Syn.shift T) (Syn.shift P) (Syn.shift U)
        (Syn.shift V) (Syn.shift x) (primePart (var 0) (Syn.shift K)) (Syn.shift q))) :
    Γ ⊢[PRAAx] frameTests R A B D e f T P U V x K q := by
  refine .andI (fixed_inverse R A _ _ e P U V x K q hk (.allImpI (.impI ?_)))
    (fixed_inverse B D _ _ f P V U x K q hk (.allImpI (.impI ?_))) <;>
    simp only [liftZ,ZT.subst_neg,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]
  · exact (h.allImpOpen.wk.impE Prf.hyp0).andE₁
  · exact (h.allImpOpen.wk.impE Prf.hyp0).andE₂

#print axioms subst_fixedInverseParts
#print axioms fixed_inverse
#print axioms fixed_tests

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
