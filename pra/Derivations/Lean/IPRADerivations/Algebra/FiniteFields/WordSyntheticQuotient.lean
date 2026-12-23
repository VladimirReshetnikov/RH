import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitRead
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Horner evaluation and synthetic division over a finite field

Digits in radix p are the base field coefficients. A quotient by X − x
may have coefficients in the extension, so its radix is p^d. In both
cases the number of coefficients is independent of the field degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteFields.RootBound

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (app)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scanStep : PTm 9 :=
  plus (var 4) (var 5) (mul (var 4) (var 5) (var 6) (var 1) (var 7))
    (coef (var 3) (var 8) (monus (var 2) (succ (var 0))))

def scan (p d H x r u L k : PTm n) :=
  app (recDef (zero : PTm 7) scanStep) (Fin.cases k (Fin.cases L (Fin.cases r (five p d H x u))))

ipra_subst scan [five,subst_counter_app,subst_counter_args]

theorem start (p d H x r u L : PTm n) :
    Γ ⊢[PRAAx] scan p d H x r u L zero ≐ zero := by
  simpa [scan] using rec_zero (Γ := Γ) (zero : PTm 7) scanStep (Fin.cases L (Fin.cases r (five p d H x u)))

theorem scan_next (p d H x r u L k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x r u L (succ k) ≐
      plus p d (mul p d H (scan p d H x r u L k) x) (coef r u (monus L (succ k))) := by
  have e := rec_succ (Γ := Γ) (zero : PTm 7) scanStep k (Fin.cases L (Fin.cases r (five p d H x u)))
  simp only [scanStep,subst_plus,subst_mul,subst_coef,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var] at e
  exact e

theorem scan_prime (p d H x u L k : PTm n) :
    Γ ⊢[PRAAx] scan p d H x p u L k ≐ OrbitRead.scan p d H x u L k := by
  ipra_induct k using [subst_scan,OrbitRead.subst_scan]
  · exact (start _ _ _ _ _ _ _).eqTrans (OrbitRead.start _ _ _ _ _ _).eqSymm
  · ipra_step [ih] using [subst_scan,OrbitRead.subst_scan]
    ipra_rw [scan_next,OrbitRead.next_digit,ih] using [subst_plus,subst_mul]

variable {p d H x r u L k : PTm n}

theorem scan_lt (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d)) (x u L k : PTm n) :
    Γ ⊢[PRAAx] lt (scan p d H x r u L k) (pw p d) := by
  ipra_cases (zero_or_succ k) as [z,s] with [h,hr,small]
  · ipra_rw [z,start] using [subst_scan]
    exact zero_lt_pw (pos h) _
  · ipra_rw [s,scan_next] using [subst_scan]
    exact plus_lt h (bound h _ _) (lt_of_lt_of_le (coef_lt _ _ _ hr) small)

private def data (p d H x r u L : PTm n) :=
  pairT (pairT p d) (pairT (pairT H x) (pairT r (pairT u L)))

private def quotientBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  let L := sndT (sndT c)
  scan (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (fstT (sndT c)) (succ L) (monus L (var 0))

/-- The quotient of a word of length L + 1 by X − x. Its coefficient
of index i is the partial Horner value after L − i steps. -/
def quotient (p d H x r u L : PTm n) :=
  code quotientBody L (pw p d) (data p d H x r u L)

ipra_subst quotient [Foundations.FiniteSetExponential.code,data,subst_ap2,subst_pairT,pw]

theorem quotient_lt (h : Γ ⊢[PRAAx] valid p d H) (x r u L : PTm n) :
    Γ ⊢[PRAAx] lt (quotient p d H x r u L) (pw (pw p d) L) :=
  code_lt quotientBody (Common.pos_of_one_le (pw_one_le (pos h) d)) _ _

theorem quotient_at (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d)) (x u : PTm n) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] coef (pw p d) (quotient p d H x r u L) k ≐
      scan p d H x r u (succ L) (monus L k) := by
  have e : Γ ⊢[PRAAx] inst2 quotientBody k (data p d H x r u L) ≐
      scan p d H x r u (succ L) (monus L k) := by
    unfold data
    ipra_eval [quotientBody,subst_scan]
  have fit := lt_congr e.eqSymm (.eqRefl _) (scan_lt h hr small x u (succ L) (monus L k))
  exact (ev_curry_of_lt quotientBody (Common.pos_of_one_le (pw_one_le (pos h) d)) hk fit).eqTrans e

#print axioms scan_prime
#print axioms scan_lt
#print axioms quotient_lt
#print axioms quotient_at

end LeanProofs.IPRA.Algebra.FiniteFields.RootBound
