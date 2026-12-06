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
open PrincipalLevelSplitRoot (formConstant form_constant_eq)
open PrincipalLevelWindowNorm (label principal_pair_with_norm stateAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bound on the reduced keys for this computed discriminant. -/
def classCount (d Q b W : PTm n) : PTm n :=
  (two*two)*inst1 (formConstant seedTerm) (parameters Q b W d)

theorem class_count_eq (d Q b W : PTm n) (dCong : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] classCount d Q b W ≐ d+one := by
  let x := parameters Q b W d
  have read : inst1 (formConstant seedTerm) x = formConstant (inst1 seedTerm x) := by
    simp only [inst1, formConstant, subst_ap2, PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero]
  have field : Γ ⊢[PRAAx] formConstant (inst1 seedTerm x) ≐ formConstant d :=
    congrAp2 quoF (congrAdd (seed_read Q b W d) (.eqRefl _)) (.eqRefl _)
  unfold classCount
  rw [show inst1 (formConstant seedTerm) (parameters Q b W d) = formConstant (inst1 seedTerm x) from read]
  exact (congrMul (.eqRefl _) field).eqTrans (form_constant_eq d dCong).eqSymm

/-- The product of the actual two selected principal primes. -/
def principalProduct (d Q b W : PTm n) : PTm n :=
  let x := parameters Q b W d
  let H := classCount d Q b W
  let cls := label (formConstant seedTerm) (computedRows windowPrime seedTerm)
  inst2 windowPrime (Pigeonhole.phpI cls H x) x*inst2 windowPrime (Pigeonhole.phpJ cls H x) x

/-- The two selected principal progression primes, their product
range and the exact norm identity at the computed coordinates. -/
def normData (d Q b W : PTm n) : Fm PTm n :=
    let x := parameters Q b W d
    let D := formConstant seedTerm
    let s := computedRows windowPrime seedTerm
    let H := classCount d Q b W
    let cls := label D s
    let i := Pigeonhole.phpI cls H x
    let j := Pigeonhole.phpJ cls H x
    let p₀ := inst2 windowPrime i x
    let p₁ := inst2 windowPrime j x
    let M := principalProduct d Q b W
    let a := stateAt s i x
    let c := stateAt s j x
    lt p₀ p₁ ⋏
      (le one (ap1 primeCode p₀) ⋏ rem p₀ Q ≐ one) ⋏
      (le one (ap1 primeCode p₁) ⋏ rem p₁ Q ≐ one) ⋏
      le (pw b (num 20)) M ⋏ le M (pw b (num 22)) ⋏
      ZT.eq (norm (ZT.ofNat (inst1 D x)) (first a c) (second a c)) (ZT.ofNat M)

theorem principal_product_bounds (d Q b W : PTm n) (data : Γ ⊢[PRAAx] normData d Q b W) :
    Γ ⊢[PRAAx] le (pw b (num 20)) (principalProduct d Q b W) ⋏
      le (principalProduct d Q b W) (pw b (num 22)) :=
  .andI data.andE₂.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂.andE₂.andE₁

/-- Produce the principal product and its norm from the original
existence statement at each required prime window. -/
theorem computed_principal_norm (d Q b W : PTm n)
    (hd : Γ ⊢[PRAAx] prime d)
    (dCong : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (divides : Γ ⊢[PRAAx] dvd ((two*two)*d) Q)
    (hb : Γ ⊢[PRAAx] le one b) (hW : Γ ⊢[PRAAx] le one W)
    (room : Γ ⊢[PRAAx] le (pw two ((two*(classCount d Q b W)+two)*W)) b)
    (supply : Γ ⊢[PRAAx] allAvailable Q b W (classCount d Q b W)) :
    Γ ⊢[PRAAx] normData d Q b W := by
  let x := parameters Q b W d
  let D := formConstant seedTerm
  let s := computedRows windowPrime seedTerm
  let H := classCount d Q b W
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
