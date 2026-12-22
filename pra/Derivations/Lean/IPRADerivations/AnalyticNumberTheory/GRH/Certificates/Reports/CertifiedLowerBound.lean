import IPRADerivations.Foundations.NaturalDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.CertificateTest
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.MeanZeroBridge
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.EvaluatorTail

/-!
# Lower bounds for later quadratic truncations

Suppose a signed certificate `V` with `‖V‖₁ ≥ 1` passes the residual test
`D · ‖c · e − Ũ ∗ V‖₁ + ‖V‖₁ · E ≤ D · c` for the regularized vector at `N`.
The test gives `E ≤ D · Kt · |Â_N(χ)|`, where `Kt = b p φ(p)` and the table
uses the dyadic weights `w(n) = rootWeight K a' b' n`. At any `M ≥ N` the
bound persists with error at most `D · Kt · ⌊p/2⌋ · w(N+1)`.

This is the finite quadratic case of `thm:cert` in `chapters/disks.tex`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.Foundations.NaturalDistance (absd absd_transfer)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (zero succ)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Regularization multiplies the absolute value at the quadratic character by `regKt p b`. -/
theorem quad_reg_abs {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (N y a b : PTm k) :
    Γ ⊢[PRAAx] absd (evP (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p)
        (evM (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p) ≐
      regKt p b * absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p) := by
  have r := reg_eval_quad rwG (N := N) (y := y) (a := a) (b := b) hp hodd
  exact (cps_absd_congr r.andE₁ r.andE₂).eqTrans (absd_scale_shift _ _ _ _)

-- Compatibility name for reverse associativity.
theorem clb_ring_assoc (D T A : PTm k) : Γ ⊢[PRAAx] D * (T * A) ≐ D * T * A := (mul_assoc _ _ _).eqSymm

/-- Apply the residual test at the quadratic character modulo an odd prime. -/
theorem quad_cert_value (vp vm : PTm 2) (c D E : PTm k) {N p y a b v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (regPB rwG) (regMB rwG) vp vm)) (gaSubNB (gaSPosB (regPB rwG) (regMB rwG) vp vm))
          p (pairT (pairT c p) (gaPar p (regPar N p y a b) v)) +
        gaNorm vp vm p v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E (D * regKt p b *
      absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)) := by
  have h := ga_cert_test (regPB rwG) (regMB rwG) vp vm quadP quadM c D E (q := p) (u := regPar N p y a b) (v := v)
      (t := p) (rcc_prime_one_le hp) (quad_mulP hp hodd) (quad_mulM hp hodd) (quad_bound p) (quad_oneP hp)
      (quad_oneM hp) hV hT
  exact le_congr (.eqRefl E)
    ((congrMul (.eqRefl D) (quad_reg_abs hp hodd N y a b)).eqTrans (clb_ring_assoc _ _ _)) h

/-- A passing residual test controls every later truncation with error determined by the period count. -/
theorem quad_certified_lower_count (vp vm : PTm 2) (c D E : PTm k) {N M p a b K a' b' v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (regPB rwG) (regMB rwG) vp vm)) (gaSubNB (gaSPosB (regPB rwG) (regMB rwG) vp vm))
          p (pairT (pairT c p) (gaPar p (regPar N p (pairT K (pairT a' b')) a b) v)) +
        gaNorm vp vm p v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E
      (D * regKt p b *
          absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p)
            (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p) +
        D * regKt p b * (half p * rootWeight K a' b' (succ N))) := by
  have h := quad_cert_value vp vm c D E (N := N) (y := pairT K (pairT a' b')) (a := a) (b := b) (v := v)
    hp hodd hV hT
  exact absd_transfer h (quad_eval_cauchy_count hp hodd K a' b' hNM)

/-- The residual certificate with the original factor `2p`. -/
theorem quad_certified_lower (vp vm : PTm 2) (c D E : PTm k) {N M p a b K a' b' v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm p v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (regPB rwG) (regMB rwG) vp vm)) (gaSubNB (gaSPosB (regPB rwG) (regMB rwG) vp vm))
          p (pairT (pairT c p) (gaPar p (regPar N p (pairT K (pairT a' b')) a b) v)) +
        gaNorm vp vm p v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E
      (D * regKt p b *
          absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p)
            (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a' b'))) p) +
        D * regKt p b * (two * p * rootWeight K a' b' (succ N))) :=
  le_trans (quad_certified_lower_count vp vm c D E (a := a) (b := b) (K := K) (a' := a') (b' := b')
    hp hodd hNM hV hT) (add_le_add_left _ (mul_le_mul_left _ (mul_le_mul_right _ (quad_count_le_budget p))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
