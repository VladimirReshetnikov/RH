import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Validity

/-!
# Translating every coordinate of a sparse matrix polynomial

Primitive recursion processes coordinates in reverse order. Every
iteration multiplies the number of rows by the fixed degree bound
N, and preserves integrality and commutation with any fixed W.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p P m s d N t W : PTm n}

def width (d N t : PTm n) := pw N t*d
ipra_subst width [pw,subst_ap2]

theorem width_zero (d N : PTm n) : Γ ⊢[PRAAx] width d N zero ≐ d :=
  (congrMul (pw_zero N) (.eqRefl d)).eqTrans (one_mul _)

theorem width_succ (d N t : PTm n) :
    Γ ⊢[PRAAx] width d N (succ t) ≐ N*width d N t := by
  unfold width
  ipra_rw [pw_succ]
  ipra_ring

private def step : PTm 3 :=
  let x := fstT (var (n := 3) 2)
  let y := sndT (var (n := 3) 2)
  let s := fstT y
  let d := fstT (sndT y)
  let N := sndT (sndT y)
  translate (sndT x) (var 1) s (width d N (var 0)) N (monus s (succ (var 0)))

def stage (m P s d N t : PTm n) :=
  ap2 (rec2 (fstT (fstT (var 0))) step) t (pairT (pairT P m) (pairT s (pairT d N)))
ipra_subst stage

theorem stage_zero (m P s d N : PTm n) :
    Γ ⊢[PRAAx] stage m P s d N zero ≐ P := by
  ipra_eval [stage]

theorem stage_succ (m P s d N t : PTm n) :
    Γ ⊢[PRAAx] stage m P s d N (succ t) ≐
      translate m (stage m P s d N t) s (width d N t) N (monus s (succ t)) := by
  ipra_eval [stage,step,subst_translate,subst_width]

def shifted (m P s d N : PTm n) := stage m P s d N s
ipra_subst shifted [subst_stage]

theorem stage_bounded (m t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] bounded P s d N) :
    Γ ⊢[PRAAx] bounded (stage m P s d N t) s (width d N t) N := by
  ipra_binduct t using [subst_bounded,subst_stage,subst_width]
  · ipra_rw [stage_zero,width_zero] using [subst_bounded]
    exact b
  · ipra_step [ih] with [hN] using [subst_bounded,subst_stage,subst_width]
    ipra_rw [stage_succ,width_succ] using [subst_bounded]
    exact translate_bounded _ _ hN ih

theorem stage_integral (s t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] integralPolynomial p m P d) :
    Γ ⊢[PRAAx] integralPolynomial p m (stage m P s d N t) (width d N t) := by
  ipra_binduct t using [subst_integralPolynomial,subst_stage,subst_width]
  · ipra_rw [stage_zero,width_zero] using [subst_integralPolynomial]
    exact a
  · ipra_step [ih] with [hp,hN] using [subst_prime,subst_integralPolynomial,subst_stage,subst_width]
    ipra_rw [stage_succ,width_succ] using [subst_integralPolynomial]
    exact translate_integral _ _ hp hN ih

theorem stage_central (s t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] centralPolynomial m P d W) :
    Γ ⊢[PRAAx] centralPolynomial m (stage m P s d N t) (width d N t) W := by
  ipra_binduct t using [subst_centralPolynomial,subst_stage,subst_width]
  · ipra_rw [stage_zero,width_zero] using [subst_centralPolynomial]
    exact a
  · ipra_step [ih] with [hN] using [subst_centralPolynomial,subst_stage,subst_width]
    ipra_rw [stage_succ,width_succ] using [subst_centralPolynomial]
    exact translate_central _ _ hN ih

#print axioms width_zero
#print axioms width_succ
#print axioms stage_zero
#print axioms stage_succ
#print axioms stage_bounded
#print axioms stage_integral
#print axioms stage_central

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate.Translation
