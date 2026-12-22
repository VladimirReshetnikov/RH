import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.CertificateTest
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.MeanZeroBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.EvaluatorTail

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
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le le_absd_l le_absd_r)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (zero succ)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: a common summand cancels in a distance -/

/-- **Target 1**: `|(T x + K) − (T y + K)| = T · |x − y|` (`AbsDiff.absd_shift_eq`, then `AbsDiff.absd_scale_eq`). -/
theorem absd_scale_shift (T x y K : PTm k) :
    Γ ⊢[PRAAx] absd (T * x + K) (T * y + K) ≐ T * absd x y :=
  (AbsDiff.absd_shift_eq (T * x) (T * y) K).eqTrans (AbsDiff.absd_scale_eq T x y)

/-! ## Target 2: the triangle inequality in the cross form -/

/-- **Target 2**: if `|(P_M + M_N) − (M_M + P_N)| ≤ B`, then `|P_N − M_N| ≤ |P_M − M_M| + B`. -/
theorem absd_cross_le {PM MM PN MN B : PTm k} (h : Γ ⊢[PRAAx] le (absd (PM + MN) (MM + PN)) B) :
    Γ ⊢[PRAAx] le (absd PN MN) (absd PM MM + B) := by
  have ha : Γ ⊢[PRAAx] le (PM + MN) ((MM + PN) + absd (PM + MN) (MM + PN)) := le_absd_l (PM + MN) (MM + PN)
  have hb : Γ ⊢[PRAAx] le (MM + PN) ((PM + MN) + absd (PM + MN) (MM + PN)) := le_absd_r (PM + MN) (MM + PN)
  have hc : Γ ⊢[PRAAx] le PM (MM + absd PM MM) := le_absd_l PM MM
  have hd : Γ ⊢[PRAAx] le MM (PM + absd PM MM) := le_absd_r PM MM
  -- `P_N ≤ (P_M + M_N + X) − M_M ≤ M_N + |P_M − M_M| + X`, and `X ≤ B`
  have h₁ : Γ ⊢[PRAAx] le PN (MN + (absd PM MM + B)) := by ipra_le sl hb + sl hc + sl h
  -- `M_N ≤ (M_M + P_N + X) − P_M ≤ P_N + |P_M − M_M| + X`, and `X ≤ B`
  have h₂ : Γ ⊢[PRAAx] le MN (PN + (absd PM MM + B)) := by ipra_le sl ha + sl hd + sl h
  exact absd_le h₁ h₂

/-! ## Target 3: the distance of the regularized vector -/

/-- **Target 3**: at the quadratic character modulo an odd prime `p`, the signed value of the regularized vector
`Ũ = (regPB rwG, regMB rwG)` is `Kt = regKt p b` times the signed value of the table `A_N`:
`|evP Ũ − evM Ũ| = Kt · |evP A_N − evM A_N|`. -/
theorem quad_reg_abs {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (N y a b : PTm k) :
    Γ ⊢[PRAAx] absd (evP (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p)
        (evM (regPB rwG) (regMB rwG) quadP quadM p (regPar N p y a b) p) ≐
      regKt p b * absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p y) p) := by
  have r := reg_eval_quad rwG (N := N) (y := y) (a := a) (b := b) hp hodd
  exact (cps_absd_congr r.andE₁ r.andE₂).eqTrans (absd_scale_shift _ _ _ _)

/-! ## Target 4: the residual test at the quadratic character -/

theorem clb_ring_assoc (D T A : PTm k) : Γ ⊢[PRAAx] D * (T * A) ≐ D * T * A := by ipra_ring

/-- **Target 4**: `ga_cert_test` at the regularized vector `Ũ` and the quadratic character modulo an odd prime
`p` (`q = t = p`): if `‖V‖₁ ≥ 1` and `D · ‖c · e − Ũ ∗ V‖₁ + ‖V‖₁ · E ≤ D · c`, then
`E ≤ D · Kt · |evP A_N − evM A_N|`. -/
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

/-! ## Target 5: every longer truncation -/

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
  have err := absd_cross_le (quad_eval_cauchy_count hp hodd K a' b' hNM)
  exact le_trans h (le_congr (.eqRefl _) (mul_add _ _ _) (mul_le_mul_left _ err))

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
