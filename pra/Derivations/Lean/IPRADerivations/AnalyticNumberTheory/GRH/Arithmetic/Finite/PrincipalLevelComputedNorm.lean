import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelComputedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrincipalLevelPrimeWindowScan
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! The original prime supply yields the selected principal level and
its integral norm through one computed table. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelComputedNorm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PrincipalLevelComputedRows (computedRows computed_reduced_rows)
open PrincipalLevelPrimeWindowScan (allAvailable parameters seed_read seedTerm windowPrime window_rows_of_availability)
open PrincipalLevelQuadraticForm (norm)
open PrincipalLevelReducedNorm (first second)
open PrincipalLevelSplitForm (field_constant_positive)
open PrincipalLevelSplitRoot (formConstant)
open PrincipalLevelWindowNorm (label principal_pair_with_norm stateAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Produce the principal product and its norm from the original
existence statement at each required prime window. -/
theorem computed_principal_norm (d Q b W : PTm n)
    (hd : Γ ⊢[PRAAx] prime d)
    (dCong : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (divides : Γ ⊢[PRAAx] dvd ((two*two)*d) Q)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (room : Γ ⊢[PRAAx] le (pw two ((two*((two*two)*inst1 (formConstant seedTerm) (parameters Q b W d))+two)*W)) b)
    (supply : Γ ⊢[PRAAx] allAvailable Q b W ((two*two)*inst1 (formConstant seedTerm) (parameters Q b W d))) :
    let x := parameters Q b W d
    let D := formConstant seedTerm
    let s := computedRows windowPrime seedTerm
    let H := (two*two)*inst1 D x
    let cls := label D s
    let i := Pigeonhole.phpI cls H x
    let j := Pigeonhole.phpJ cls H x
    let p₀ := inst2 windowPrime i x
    let p₁ := inst2 windowPrime j x
    let M := p₀*p₁
    let a := stateAt s i x
    let c := stateAt s j x
    Γ ⊢[PRAAx] lt p₀ p₁ ⋏
      (le one (ap1 primeCode p₀) ⋏ rem p₀ Q ≐ one) ⋏
      (le one (ap1 primeCode p₁) ⋏ rem p₁ Q ≐ one) ⋏
      le (pw b (num 20)) M ⋏ le M (pw b (num 22)) ⋏
      ZT.eq (norm (ZT.ofNat (inst1 D x)) (first a c) (second a c)) (ZT.ofNat M) := by
  intro x D s H cls i j p₀ p₁ M a c
  let loaded := inst1 seedTerm x
  have read : Γ ⊢[PRAAx] d ≐ loaded := (seed_read Q b W d).eqSymm
  have primeLoaded := LeanProofs.IPRA.AnalyticNumberTheory.Valuation.prime_congr read hd
  have residueLoaded : Γ ⊢[PRAAx] rem loaded (num 8) ≐ num 7 :=
    (congrAp2 remF read (.eqRefl _)).eqSymm.eqTrans dCong
  have dividesLoaded : Γ ⊢[PRAAx] dvd ((two*two)*loaded) Q :=
    LeanProofs.IPRA.dvd_congr_left (congrMul (.eqRefl _) read) divides
  have hD : Γ ⊢[PRAAx] le one (inst1 D x) := by
    simpa only [D, loaded, inst1, formConstant, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero] using
      field_constant_positive loaded residueLoaded
  have rows := window_rows_of_availability Q b W d H supply
  exact principal_pair_with_norm D windowPrime s x Q b W hD hb hW room rows
    (computed_reduced_rows windowPrime seedTerm x Q b W H primeLoaded residueLoaded hQ dividesLoaded rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelComputedNorm
