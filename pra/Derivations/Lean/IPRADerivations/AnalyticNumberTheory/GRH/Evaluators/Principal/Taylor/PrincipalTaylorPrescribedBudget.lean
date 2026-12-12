import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonPoleTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCommonTaylorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedGridResolutionTerm
import IPRADerivations.Core.OrderTactics

/-! A geometric cutoff paid directly by the term count and coefficient
reserve at the original principal Taylor stage. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPrescribedBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open PrincipalTaylorCommonPoleTable (commonClock)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius)
open RawCharacterPrunedSampling (shortCutoff inputPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def offset (q J : PTm n) : PTm n :=
  let A := anchor J
  let M := pw two (num 11)*succ q*pw (succ A) two
  let V := pw two (num 7)*A
  strictBinaryLength (two*M*V)

def suffixPrecision (q J s k : PTm n) : PTm n := s+binaryLength (termCountFor q J k)

def shell (q J s k : PTm n) : PTm n := num 129*suffixPrecision q J s k

def cutoff (q J s k : PTm n) : PTm n := shortCutoff q (shell q J s k)

def radius (q J s k : PTm n) : PTm n := binaryLength q+two*shell q J s k

def phasePrecision (q J s k : PTm n) : PTm n := inputPrecision s (cutoff q J s k)

/-- The linear payment test uses the actual stride and offset from
`termCountFor`. It is independent of the rational vertex. -/
def payment (q J s k : PTm n) : Fm PTm n :=
  le (s+num 5*radius q J s k+two) (num 128*(k+offset q J))

structure Guards (Γ : List (Fm PTm n)) (q J s k : PTm n) : Prop where
  radiusCap : Γ ⊢[PRAAx] le (cutoff q J s k) (unit (radius q J s k))
  shorter : Γ ⊢[PRAAx] le (cutoff q J s k) (PrincipalTaylorCoefficientProgram.cutoff J (coefficientPrecisionFor q J k))
  mesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (phasePrecision q J s k) (radius q J s k) (anchor J))
    (commonClock q J k)
  adjacent : Γ ⊢[PRAAx] le (phasePrecision q J s k+one+num 4*(radius q J s k*anchor J))
    (pred (termCountFor q J k))
  suffix : Γ ⊢[PRAAx] le (unit (num 257*suffixPrecision q J s k)) (cutoff q J s k)
  sumPaid : Γ ⊢[PRAAx] le (termCountFor q J k*unit s) (unit (suffixPrecision q J s k))

structure WindowGuards (Γ : List (Fm PTm n)) (q J s k t e : PTm n) : Prop where
  radiusCap : Γ ⊢[PRAAx] le (shortCutoff q t) (unit (binaryLength q+two*t))
  shorter : Γ ⊢[PRAAx] le (shortCutoff q t) (PrincipalTaylorCoefficientProgram.cutoff J (coefficientPrecisionFor q J k))
  mesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (inputPrecision s (shortCutoff q t)) (binaryLength q+two*t) (anchor J))
    (commonClock q J k)
  adjacent : Γ ⊢[PRAAx] le (inputPrecision s (shortCutoff q t)+one+num 4*((binaryLength q+two*t)*anchor J))
    (pred (termCountFor q J k))
  suffix : Γ ⊢[PRAAx] le (unit (e*suffixPrecision q J s k)) (shortCutoff q t)
  sumPaid : Γ ⊢[PRAAx] le (termCountFor q J k*unit s) (unit (suffixPrecision q J s k))

private theorem product {x y a b : PTm n} (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b)) :
    Γ ⊢[PRAAx] le (x*y) (unit (a+b)) :=
  le_congr (.eqRefl _) (pw_add two a b).eqSymm (le_mul_mono hx hy)

private theorem length_paid {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (binaryLength x) b :=
  (lt_or_le b (binaryLength x)).orE (.botE _ (.impE (binary_length_minimal x b Prf.hyp0) h.wk)) Prf.hyp0

private theorem strict_bound (x : PTm n) : Γ ⊢[PRAAx] le x (unit (strictBinaryLength x)) := by
  ipra_le! with [Common.le_add_monus (Γ := Γ) x one, (binary_length_correct (two+monus x one)).andE₁]
    using [strictBinaryLength, unit]

private theorem anchor_two (J : PTm n) : Γ ⊢[PRAAx] le two (anchor J) := by
  have e10 : Γ ⊢[PRAAx] pw two (num 10) ≐ num 1024 := pw_numeral 2 10
  ipra_le! with [e10, GaussianFactorBudget.power_positive (Γ := Γ) (J+num 12) two (by ipra_pos)] using [anchor]

/-- The literal coefficient clock already pays the full literal term
count, through its existing `(A+1)^M` factor. -/
theorem coefficient_reserve (q J k : PTm n) :
    Γ ⊢[PRAAx] le (termCountFor q J k) (coefficientPrecisionFor q J k) := by
  let A := anchor J
  let M := termCountFor q J k
  let L := succ M*pw (succ A) M
  have p : Γ ⊢[PRAAx] le (unit M) (pw (succ A) M) := by ipra_pow_le with [anchor_positive (Γ := Γ) J] using [unit]
  have paid := LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
    (by ipra_le! with [p, strict_bound (Γ := Γ) L] using [L] : Γ ⊢[PRAAx] le (unit M) (unit (strictBinaryLength L)))
  ipra_le! with [paid] using [coefficientPrecisionFor, M, L]

private theorem mesh_le (P B A : PTm n) (hA : Γ ⊢[PRAAx] le two A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B A) (P+one+num 4*(B*A)) := by
  have p3 : Γ ⊢[PRAAx] le (pw (num 3) (B*A)) (unit (two*(B*A))) := by ipra_pow_le using [unit]
  have a : Γ ⊢[PRAAx] le A (unit A) := le_trans (le_succ_self A) (RationalClosure.succ_le_two_pow A)
  have bit := length_paid (product p3 (product a (by ipra_pow_le : Γ ⊢[PRAAx] le two (unit one))))
  change Γ ⊢[PRAAx] le (P+(binaryLength (pw (num 3) (B*A)*(A*two))+two)) (P+one+num 4*(B*A))
  ipra_le! with [bit, mul_le_mul_right A hB, hA]

/-- All finite cutoff and row guards follow from the one linear
payment and positivity of the original modulus. -/
theorem window_guards (q J s k t e : PTm n) (hq : Γ ⊢[PRAAx] le one q) (he : Γ ⊢[PRAAx] le one e)
    (hpay : Γ ⊢[PRAAx] le (s+num 5*(binaryLength q+two*t)+two) (num 128*(k+offset q J)))
    (hexponent : Γ ⊢[PRAAx] le (e*suffixPrecision q J s k) (two*t)) :
    WindowGuards Γ q J s k t e := by
  let H := shortCutoff q t; let B := binaryLength q+two*t; let P := inputPrecision s H
  let r := suffixPrecision q J s k; let A := anchor J; let M := termCountFor q J k
  let S := coefficientPrecisionFor q J k; let f := P+one+num 4*(B*A)
  have hA : Γ ⊢[PRAAx] le one A := anchor_positive J
  have mw : Γ ⊢[PRAAx] M ≐ (num 128*(k+offset q J))*A :=
    (congrMul (congrMul (pw_numeral 2 7) (.eqRefl A)) (.eqRefl (k+offset q J))).eqTrans (by ipra_ring)
  have cap : Γ ⊢[PRAAx] le H (unit B) := product (binary_length_correct q).andE₁ (le_refl (unit (two*t)))
  have hP : Γ ⊢[PRAAx] le P (s+B) := add_le_add_left s (length_paid cap)
  have fM : Γ ⊢[PRAAx] le (succ f) M := by
    ipra_le! with [mw, mul_le_mul_left A hpay, mul_le_mul_left (s+B+two) hA, hP] using [f, B]
  have degree : Γ ⊢[PRAAx] le f (pred M) :=
    Order.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J k)) fM)
  have reserve := coefficient_reserve (Γ := Γ) q J k
  have ufit := unit_monotone (by ipra_le! with [mul_le_mul_left B hA, fM, reserve] using [f] : Γ ⊢[PRAAx] le B (succ S))
  have H_fit : Γ ⊢[PRAAx] le H (PrincipalTaylorCoefficientProgram.cutoff J S) := by
    ipra_le! with [cap, ufit, mul_le_mul_right (unit (succ S)) hA] using [PrincipalTaylorCoefficientProgram.cutoff, unit]
  have hk : Γ ⊢[PRAAx] le one (k+offset q J) := by ipra_pos [QuarticTaylorBudgets.strictBinaryLength_positive (Γ := Γ) _]
  have Mtwo : Γ ⊢[PRAAx] le two M := by ipra_le! with [mw, le_mul_mono hk hA]
  have bit : Γ ⊢[PRAAx] le one (binaryLength M) := (lt_or_le zero (binaryLength M)).orE Prf.hyp0 (by
    have eq : (le (binaryLength M) zero :: Γ) ⊢[PRAAx] binaryLength M ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    exact not_succ_le_self one _ (le_trans Mtwo.wk
      (le_congr (.eqRefl _) ((congrAp2 powF eq (.eqRefl two)).eqTrans (pw_zero two)) (binary_length_correct M).andE₁)))
  have hB : Γ ⊢[PRAAx] le one B := by
    have hre : Γ ⊢[PRAAx] le (one*(s+binaryLength M)) (two*t) :=
      le_trans (mul_le_mul_right (suffixPrecision q J s k) he) hexponent
    ipra_le! with [hre, bit] using [B]
  have mesh : Γ ⊢[PRAAx] le (meshPrecisionAtRadius P B A) (commonClock q J k) :=
    le_trans (mesh_le P B A (anchor_two J) hB)
      (le_trans (le_of_lt fM) (le_trans reserve (le_trans (le_add_right _ _) (le_add_right _ _))))
  have tail : Γ ⊢[PRAAx] le (unit (e*r)) H := le_trans (unit_monotone hexponent)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (two*t)) hq))
  have sum : Γ ⊢[PRAAx] le (M*unit s) (unit r) :=
    le_congr (.eqRefl _) (congrAp2 powF (add_comm _ _) (.eqRefl two))
      (product (binary_length_correct M).andE₁ (le_refl (unit s)))
  exact ⟨cap,H_fit,mesh,degree,tail,sum⟩

/-- All finite cutoff and row guards follow from the one linear
payment and positivity of the original modulus. -/
theorem guards (q J s k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hpay : Γ ⊢[PRAAx] payment q J s k) :
    Guards Γ q J s k :=
  let fit := window_guards q J s k (shell q J s k) (num 257) hq (Common.one_le_succ (num 256)) hpay
    (by unfold shell; ipra_le 𝔞 (suffixPrecision q J s k))
  ⟨fit.radiusCap,fit.shorter,fit.mesh,fit.adjacent,fit.suffix,fit.sumPaid⟩

open CountedGridResolutionTerm (majorantT precisionExponentT resolutionT)
open PrincipalRightGridFormula (samplingPrecisionT)

def majorantBits (q J : PTm n) : PTm n := binaryLength (two*majorantT q (J+num 8))

def prescribedStage (q J L : PTm n) : PTm n := samplingPrecisionT (resolutionT q L (J+num 8))

private theorem double_unit (b : PTm n) : Γ ⊢[PRAAx] unit (succ b) ≐ unit b+unit b :=
  (pw_succ two b).eqTrans (by unfold unit; ipra_ring)

private theorem strict_at_unit (b : PTm n) : Γ ⊢[PRAAx] strictBinaryLength (unit b) ≐ succ b := by
  let U := unit b
  let V := two+monus U one
  let d := binaryLength V
  have eq : Γ ⊢[PRAAx] V ≐ succ U := by
    ipra_rw [eq_add_of_le (unit_positive (Γ := Γ) b)]
    dsimp only [V]
    ipra_ring
  have h : Γ ⊢[PRAAx] le V (unit (succ b)) := by ipra_le! with [eq, double_unit (Γ := Γ) b, unit_positive (Γ := Γ) b]
  have small : Γ ⊢[PRAAx] le (succ b) d := (lt_or_le b d).orE Prf.hyp0 (by
    have over : (le d b :: Γ) ⊢[PRAAx] le V U := le_trans (binary_length_correct V).andE₁ (unit_monotone Prf.hyp0)
    exact not_succ_le_self U _ (le_congr eq.wk (.eqRefl _) over))
  exact le_antisymm (length_paid h) small

/-- The original grid stage is the actual counted-grid exponent plus
four. This is an object equality of the unchanged scorer terms. -/
theorem prescribed_stage_eq (q J L : PTm n) :
    Γ ⊢[PRAAx] prescribedStage q J L ≐ majorantBits q J*(num 13+num 11*binaryLength (num 128*L))+num 4 := by
  let E := precisionExponentT q L (J+num 8)
  exact (congrAdd (.eqRefl two) (strict_at_unit (succ E))).eqTrans
    (by change Γ ⊢[PRAAx] two+succ (succ E) ≐ E+num 4; ipra_ring)

private theorem strict_cap {x b : PTm n} (h : Γ ⊢[PRAAx] le x (unit b)) :
    Γ ⊢[PRAAx] le (strictBinaryLength x) (b+two) := by
  have grow : Γ ⊢[PRAAx] unit (b+two) ≐ num 4*unit b := by ipra_pow_eq using [unit]
  exact length_paid (by ipra_le! with [grow, unit_positive (Γ := Γ) b, h, Common.monus_le_self (Γ := Γ) x one])

/-- The original report magnitude controls both the anchor and modulus. -/
theorem majorant_caps (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let B := majorantBits q J
    Γ ⊢[PRAAx] le (num 18) B ⋏ le (anchor J) (unit B) ⋏ le (succ q) (unit B) := by
  let X := two*majorantT q (J+num 8); let V := J+num 8+num 8; let B := majorantBits q J
  have shape : Γ ⊢[PRAAx] X ≐ (num 512*succ q)*pw V two := by unfold X majorantT V; ipra_ring
  have coeff : Γ ⊢[PRAAx] le (num 1024) (num 512*succ q) := by ipra_le! with [hq]
  have square : Γ ⊢[PRAAx] le (num 256) (pw V two) :=
    le_congr (pw_numeral 16 2) (.eqRefl _) (by ipra_pow_le using [V])
  have large : Γ ⊢[PRAAx] le (unit (num 18)) X :=
    le_congr ((pw_numeral 2 18).eqTrans (by ipra_ring)).eqSymm shape.eqSymm (le_mul_mono coeff square)
  have ach : Γ ⊢[PRAAx] le (anchor J) X :=
    le_congr (congrMul (pw_numeral 2 10) (.eqRefl _)).eqSymm shape.eqSymm (le_mul_mono coeff (by ipra_pow_le using [V]))
  have qch : Γ ⊢[PRAAx] le (succ q) X :=
    le_congr (Common.mul_one_right _) shape.eqSymm (le_mul_mono (by ipra_le!) (by ipra_le! with [square]))
  have cap : Γ ⊢[PRAAx] le X (unit B) := (binary_length_correct X).andE₁
  exact .andI (LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans large cap))
    (.andI (le_trans ach cap) (le_trans qch cap))

private theorem offset_bound (q J B : PTm n) (hA : Γ ⊢[PRAAx] le (anchor J) (unit B))
    (hq : Γ ⊢[PRAAx] le (succ q) (unit B)) : Γ ⊢[PRAAx] le (offset q J) (num 4*B+num 23) := by
  let A := anchor J
  have hAs : Γ ⊢[PRAAx] le (succ A) (unit (succ B)) := by
    ipra_le! with [hA, unit_positive (Γ := Γ) B, double_unit (Γ := Γ) B]
  have sq : Γ ⊢[PRAAx] le (pw (succ A) two) (unit (succ B*two)) :=
    le_congr (.eqRefl _) (pw_pow two (succ B) two) (pw_le_pw two hAs)
  have all := product (product (by ipra_pow_le : Γ ⊢[PRAAx] le two (unit one))
    (product (product (le_refl (unit (num 11))) hq) sq)) (product (le_refl (unit (num 7))) hA)
  exact le_congr (.eqRefl _) (by ipra_ring) (strict_cap all)

private theorem prescribed_caps (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let B := majorantBits q J
    let v := binaryLength (num 128*L)
    let k := prescribedStage q J L
    Γ ⊢[PRAAx] le (num 10) B ⋏ le (num 10) v ⋏ le (binaryLength (termCountFor q J k)) (two*B+v+num 13) ⋏
      le (binaryLength q) B := by
  intro B v k
  let w := offset q J
  have caps := majorant_caps q J hq
  have hB : Γ ⊢[PRAAx] le (num 10) B := by ipra_le! with [caps.andE₁]
  have Bpos : Γ ⊢[PRAAx] le one B := by ipra_pos [hB]
  have hv : Γ ⊢[PRAAx] le (num 10) v := LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
    (le_trans (le_congr ((pw_numeral 2 10).eqTrans (by ipra_ring)).eqSymm (.eqRefl _) (mul_le_mul_left (num 128) hL))
      (binary_length_correct (num 128*L)).andE₁)
  have kw : Γ ⊢[PRAAx] le (k+w) (B*(num 44+num 11*v)) := by
    ipra_le! with [offset_bound q J B caps.andE₂.andE₁ caps.andE₂.andE₂, Bpos,
      (prescribed_stage_eq q J L : Γ ⊢[PRAAx] k ≐ B*(num 13+num 11*v)+num 4)] using [w]
  have linear : Γ ⊢[PRAAx] le (num 44+num 11*v) (unit (num 6+v)) := le_trans (by ipra_le 53 * 𝔞 v + 20)
    (le_congr (congrMul (pw_numeral 2 6) (.eqRefl _)) (.eqRefl _)
      (product (le_refl (unit (num 6))) (RationalClosure.succ_le_two_pow v)))
  have mbit := length_paid (show Γ ⊢[PRAAx] le (termCountFor q J k) (unit (two*B+v+num 13)) from
    le_congr (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _))
      (product (product (le_refl (unit (num 7))) caps.andE₂.andE₁)
        (le_trans kw (product (le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)) linear))))
  exact .andI hB (.andI hv (.andI mbit (length_paid (le_trans (le_succ_self q) caps.andE₂.andE₂))))

/-- The unchanged original report stage pays the sharper comparison
at every requested precision up to seven times the majorant bit length. -/
theorem prescribed_payment (q J L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hs : Γ ⊢[PRAAx] le s (num 7*majorantBits q J)) :
    Γ ⊢[PRAAx] payment q J s (prescribedStage q J L) ⋏ le s (prescribedStage q J L) := by
  have caps := prescribed_caps q J L hq hL
  have ek := prescribed_stage_eq (Γ := Γ) q J L
  have p1 := mul_le_mul_right (binaryLength (num 128*L)) caps.andE₁
  have p2 := mul_le_mul_left (majorantBits q J) caps.andE₂.andE₁
  exact .andI (by ipra_le! with [hs, caps.andE₁, caps.andE₂.andE₂.andE₁, caps.andE₂.andE₂.andE₂, p1, p2, ek]
      using [payment, radius, shell, suffixPrecision])
    (by ipra_le! with [hs, ek])


/-- The active report radius allows the short pole-corrected cutoff
with geometric exponent ten times the suffix precision. -/
def activeShell (q J s k : PTm n) : PTm n := num 5*suffixPrecision q J s k

/-- The precision for the quarter-gap tail can exceed the original sample
stage by the budget for the finite prefix and suffix numerators. -/
theorem active_guards_extended (q J L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le s (prescribedStage q J L+num 60*majorantBits q J)) :
    let k := prescribedStage q J L
    WindowGuards Γ q J s k (activeShell q J s k) (num 9) := by
  have caps := prescribed_caps q J L hq hL
  have ek := prescribed_stage_eq (Γ := Γ) q J L
  have p1 := mul_le_mul_right (binaryLength (num 128*L)) caps.andE₁
  have p2 := mul_le_mul_left (majorantBits q J) caps.andE₂.andE₁
  exact window_guards q J s (prescribedStage q J L) (activeShell q J s (prescribedStage q J L)) (num 9) hq
    (by ipra_pos) (by ipra_le! with [hs, caps.andE₁, caps.andE₂.andE₂.andE₁, caps.andE₂.andE₂.andE₂, p1, p2, ek]
      using [activeShell, suffixPrecision]) (by ipra_le! using [activeShell])

theorem active_guards (q J L s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hs : Γ ⊢[PRAAx] le s (prescribedStage q J L+num 4*majorantBits q J)) :
    let k := prescribedStage q J L
    WindowGuards Γ q J s k (activeShell q J s k) (num 9) :=
  active_guards_extended q J L s hq hL (by ipra_le! with [hs])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPrescribedBudget
