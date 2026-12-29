import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignature
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitClass

/-! # Restricting a class function to a power trace signature

The restricted weight is the original weight on a chosen signature
and zero elsewhere. Cyclicity of the signature preserves centrality
on the packed unit group. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (condVal subst_condVal condVal_zero condVal_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 2} {p k s m N b x X Y : PTm n}

def signatureArgs (p k s m N b x : PTm n) :=
  pairT (pairT (pairT p k) (pairT s m)) (pairT (pairT N b) x)

ipra_subst signatureArgs [subst_pairT]

def signatureWeight (D : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let key := liftedSignature (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (var 0)
  condVal (eqb key (sndT (fstT v))) (inst2 D (var 0) (sndT v)) scalarZero

theorem signatureWeight_at (D : PTm 2) (p k s m N b x X : PTm n) :
    Γ ⊢[PRAAx] inst2 (signatureWeight D) X (signatureArgs p k s m N b x) ≐
      condVal (eqb (liftedSignature p k s m N X) b) (inst2 D X x) scalarZero := by
  ipra_eval! [signatureWeight,signatureArgs,subst_condVal,subst_liftedSignature,subst_inst2,subst_scalarZero]

theorem signatureWeight_hit (D : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] liftedSignature p k s m N X ≐ b) :
    Γ ⊢[PRAAx] inst2 (signatureWeight D) X (signatureArgs p k s m N b x) ≐ inst2 D X x :=
  (signatureWeight_at _ _ _ _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq h))

theorem signatureWeight_miss (D : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] neg (liftedSignature p k s m N X ≐ b)) :
    Γ ⊢[PRAAx] inst2 (signatureWeight D) X (signatureArgs p k s m N b x) ≐ scalarZero :=
  (signatureWeight_at _ _ _ _ _ _ _ _ _).eqTrans (condVal_zero (eqb_of_ne h))

theorem signatureWeight_swap (N b : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le s k)
    (h : Γ ⊢[PRAAx] centralUnits D (pw p k) m x)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m)) (tx : Γ ⊢[PRAAx] frameTest (pw p k) m m X ≐ one)
    (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m)) (ty : Γ ⊢[PRAAx] frameTest (pw p k) m m Y ≐ one) :
    let f := fun Z => inst2 (signatureWeight D) Z (signatureArgs p k s m N b x)
    Γ ⊢[PRAAx] rationalEq (f (mul (pw p k) m m m X Y)) (f (mul (pw p k) m m m Y X)) := by
  have e := liftedSignature_cyclic N hp hs hx hy
  have c := centralUnits_at h hx tx hy ty
  ipra_cases (eq_or_ne (liftedSignature p k s m N (mul (pw p k) m m m Y X)) b) as [hit,miss] with [e,c]
  · ipra_rw [signatureWeight_hit D x (e.eqTrans hit),signatureWeight_hit D x hit] using [subst_rationalEq]
    exact c
  have miss' := Prf.impI (miss.wk.impE (e.wk.eqSymm.eqTrans Prf.hyp0))
  ipra_rw [signatureWeight_miss D x miss',signatureWeight_miss D x miss] using [subst_rationalEq]
  exact rationalEq_refl _

theorem signatureWeight_central (N b : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le s k)
    (h : Γ ⊢[PRAAx] centralUnits D (pw p k) m x) :
    Γ ⊢[PRAAx] centralUnits (signatureWeight D) (pw p k) m (signatureArgs p k s m N b x) := by
  unfold centralUnits centralUnitRow
  ipra_enter [hx,tx,hy,ty] with [hp,hs,h] using [Fermat.subst_prime,subst_centralUnits,subst_size,
    subst_frameTest,subst_rationalEq,subst_mul,subst_inst2,subst_signatureArgs,subst_ap2]
  exact signatureWeight_swap _ _ hp hs h hx tx hy ty

#print axioms signatureWeight_at
#print axioms signatureWeight_hit
#print axioms signatureWeight_miss
#print axioms signatureWeight_swap
#print axioms signatureWeight_central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
