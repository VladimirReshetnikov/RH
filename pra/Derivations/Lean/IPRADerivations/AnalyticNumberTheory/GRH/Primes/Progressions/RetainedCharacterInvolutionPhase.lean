import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterSample
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterInvolutionColumn
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! Every retained character has a real phase at a unit involution,
including characters with nonreal values at other residues. This reads
the original Machin observation at the ordinary RH twist class. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterInvolutionPhase

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count rawAt retained_validity)
open RawExponentTableProgram (totientT rawDigit subst_rawDigit)
open RawCharacterVerifier (identitySyntax nonzeroT)
open ChangedLevelExponentPacketValidity (source_support_at source_product_at digitMul_units)
open ChangedLevelCharacterSamples (sample)
open GeneratedRealCharacterDigits (zero_or_half)
open GeneratedRealCharacterTable (digit subst_digit exponent_bound)
open GeneratedRealCharacterSample (signedPoint subst_signedPoint visible_sign sample_near_signed_of_exponent)
open CharacterHalfTurnReadback (halfTurnClock)
open RetainedCharacterInvolutionColumn (ordinary_twist_class)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalDistanceOrder (distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem visible_digit (q o a : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (ha : Γ ⊢[PRAAx] lt a q) (unitA : Γ ⊢[PRAAx] gcd a q ≐ one) :
    Γ ⊢[PRAAx] nonzeroT (digit q o a) ≐ one :=
  (source_support_at q o a ho ha).eqTrans (eqb_of_eq unitA)

/-- The exponent at a unit whose square is the identity is zero or a
half-turn. The input character may have arbitrary order. -/
theorem involution_exponent (q o a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (ha : Γ ⊢[PRAAx] lt a q)
    (unitA : Γ ⊢[PRAAx] gcd a q ≐ one) (square : Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q) :
    let H := totientT q
    let e := monus (digit q o a) one
    Γ ⊢[PRAAx] e ≐ zero ⋎ e+e ≐ H := by
  intro H e
  have bit := visible_digit q o a ho ha unitA
  have product := (source_product_at q o a a ho ha ha).eqTrans (digitMul_units H _ _ bit bit)
  have identity : Γ ⊢[PRAAx] digit q o (rem one q) ≐ one :=
    (retained_validity q o ho).andE₁
  have same : Γ ⊢[PRAAx] digit q o (rem (a*a) q) ≐ digit q o (rem one q) := by
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q, .eqRefl o, square] using [subst_digit]
  have eq : Γ ⊢[PRAAx] succ (rem (e+e) H) ≐ one := product.eqSymm.eqTrans (same.eqTrans identity)
  have hzero := succ_inj eq
  exact zero_or_half e H (AnalyticNumberTheory.Order.phi_pos hq) (exponent_bound q o a hq ho ha) hzero

theorem involution_sample_near_sign (q o a p s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (ha : Γ ⊢[PRAAx] lt a q)
    (unitA : Γ ⊢[PRAAx] gcd a q ≐ one) (square : Γ ⊢[PRAAx] rem (a*a) q ≐ rem one q)
    (hp : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) p) :
    Γ ⊢[PRAAx] (signedPoint q o a ≐ qone ⋎ signedPoint q o a ≐ qnegative qone) ⋏
      distanceBounded (sample q o p a) (signedPoint q o a) one (unit s) := by
  have remainder := (Division.div_mod_of_lt hq ha).andE₂
  have phase := involution_exponent q o a hq ho ha unitA square
  have ref : Γ ⊢[PRAAx] (monus (digit q o (rem a q)) one ≐ zero) ⋎
      (monus (digit q o (rem a q)) one + monus (digit q o (rem a q)) one ≐ totientT q) := by
    ipra_rw [remainder] using [subst_digit]
    exact phase
  have same : Γ ⊢[PRAAx] signedPoint q o (rem a q) ≐ signedPoint q o a := by
    ipra_congr (signedPoint (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q, .eqRefl o, remainder] using [subst_signedPoint]
  have bit := visible_digit q o a ho ha unitA
  have present : Γ ⊢[PRAAx] neg (digit q o a ≐ zero) := by
    ipra_enter [zeroDigit] with [bit]
    have no := (congrMonus (.eqRefl one) (eqb_of_eq zeroDigit)).eqTrans (monus_self one)
    exact succ_ne_zero (a := zero) (bit.eqSymm.eqTrans no)
  exact .andI (visible_sign q o a present) (distance_congr (.eqRefl _) same (.eqRefl _) (.eqRefl _)
    (sample_near_signed_of_exponent q o p a s hq ho ref hp))

/-- The actual retained sample at 9239 modulo 18480 is within the
requested dyadic tolerance of its exact real sign. -/
theorem ordinary_sample_near_sign (o p s : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count (num 18480)))
    (hp : Γ ⊢[PRAAx] le (halfTurnClock (totientT (num 18480)) s) p) :
    let q : PTm n := num 18480
    let a : PTm n := num 9239
    Γ ⊢[PRAAx] (signedPoint q o a ≐ qone ⋎ signedPoint q o a ≐ qnegative qone) ⋏
      distanceBounded (sample q o p a) (signedPoint q o a) one (unit s) := by
  intro q a
  ipra_rcases (ordinary_twist_class (Γ := Γ)) as ⟨unitA, square⟩
  have hq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le (by dsimp only [q]; ipra_le!)
  have ha : Γ ⊢[PRAAx] lt a q := by dsimp only [q, a]; ipra_le!
  exact involution_sample_near_sign q o a p s hq ho ha unitA square hp

#print axioms ordinary_sample_near_sign

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterInvolutionPhase
