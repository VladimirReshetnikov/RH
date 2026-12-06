import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelAlignedRawPrefix

/-! Choose a logarithmic-size head scale for the actual cofinal raw sum. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadScale

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelAlignedRawPrefix (cofinal_start)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open RawCharacterCofinalTail (cost)
open RawCharacterPrunedSampling (shortCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tailConstant (R : PTm n) :=
  two*(pw (num 3) (num 8)+one)*(num 3+num 3*(num 9*R+two))+num 9

private theorem cost_bound (q R : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (cost q R) (tailConstant R*(q*q)) := by
  let C : PTm n := pw (num 3) (num 8)+one
  let A := num 9*R+two
  have intermediate : Γ ⊢[PRAAx] le (num 3+(num 3*q)*A) ((num 3+num 3*A)*q) := by
    ipra_le 3*sl hq
  have first := mul_le_mul_left (two*(q*C)) intermediate
  have rest : Γ ⊢[PRAAx] le (num 3*(num 3*q)) (num 9*(q*q)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 9*q) hq)
  exact le_congr (.eqRefl _) (by dsimp only [A,C,tailConstant]; ipra_ring) (add_le_add₂ first rest)

private def start (q R : PTm n) := binaryLength (two*tailConstant R)+two*binaryLength q

/-- The chosen raw tail index is linear in the bit-length of the
modulus at bounded height. -/
def headStage (q R : PTm n) := start q R+R

/-- Every index in the corresponding head is at most two to this
explicit logarithmic budget. -/
def headLogBudget (q R : PTm n) := binaryLength q+two*headStage q R

ipra_subst headLogBudget [headStage,start,tailConstant,subst_binaryLength,pw]

theorem head_guards (q R : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let t := headStage q R
    let H := shortCutoff q t
    Γ ⊢[PRAAx] le R H ⋏ le (two*cost q R) (unit t) ⋏ le H (unit (headLogBudget q R)) := by
  let C := two*tailConstant R
  let a := binaryLength C
  let b := binaryLength q
  let t := headStage q R
  let H := shortCutoff q t
  have stage0 : Γ ⊢[PRAAx] le (a+two*b) t := le_add_right _ _
  have hR : Γ ⊢[PRAAx] le R H := by
    have raw := cofinal_start (start q R) q R one hq (le_refl one)
    have move : Γ ⊢[PRAAx] shortCutoff q (one*(start q R+R)) ≐ H :=
      congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl _) (one_mul (start q R+R))) (.eqRefl two))
    exact le_congr (.eqRefl _) move raw
  have hb := (binary_length_correct (Γ := Γ) q).andE₁
  have ha := (binary_length_correct (Γ := Γ) C).andE₁
  have sq : Γ ⊢[PRAAx] le (q*q) (unit (two*b)) :=
    le_congr (.eqRefl _) ((pw_add two b b).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
      (Common.mul_le_mul hb hb)
  have power : Γ ⊢[PRAAx] le (C*(q*q)) (unit (a+two*b)) :=
    le_congr (.eqRefl _) (pw_add two a (two*b)).eqSymm (Common.mul_le_mul ha sq)
  have rawCost : Γ ⊢[PRAAx] le (two*cost q R) (unit t) :=
    le_trans (le_congr (.eqRefl _) (mul_assoc two (tailConstant R) (q*q)).eqSymm
      (mul_le_mul_left two (cost_bound q R hq))) (le_trans power (unit_monotone stage0))
  have head : Γ ⊢[PRAAx] le H (unit (headLogBudget q R)) :=
    le_congr (.eqRefl _) (pw_add two b (two*t)).eqSymm (mul_le_mul_right (unit (two*t)) hb)
  exact .andI hR (.andI rawCost head)

/-- At height one the logarithmic head budget has this explicit
affine bound in the modulus bit length. -/
theorem unit_height_log_budget (q : PTm n) :
    Γ ⊢[PRAAx] le (headLogBudget q one) (num 54+num 5*binaryLength q) := by
  let U : PTm n := pw (num 3) (num 8)+one
  let V : PTm n := num 3+num 3*(num 9*one+two)
  let D (k : ℕ) : PTm n := pw two (num k)
  have p : Γ ⊢[PRAAx] le (pw (num 3) (num 8)) (D 16) := by
    have base : Γ ⊢[PRAAx] le (num 3 : PTm n) (pw two two) :=
      le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (le_succ_self (num 3))
    exact le_congr (.eqRefl _) ((pw_pow two two (num 8)).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl two))) (pw_le_pw (num 8) base)
  have hPow : Γ ⊢[PRAAx] le one (D 16) := pw_one_le Common.one_le_two _
  have uBound : Γ ⊢[PRAAx] le U (D 17) := by
    have grow : Γ ⊢[PRAAx] D 17 ≐ two*D 16 :=
      (pw_succ two (num 16)).eqTrans (mul_comm _ _)
    exact le_congr (.eqRefl _) grow.eqSymm
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ p hPow))
  have vBound : Γ ⊢[PRAAx] le V (D 6) := by
    refine le_congr (.eqRefl _) (pw_numeral 2 6).eqSymm ?_
    apply le_of_eq_add (d := num 28)
    dsimp only [V]
    ipra_ring
  have double : Γ ⊢[PRAAx] le (two*(two*U*V)) (D 25) := by
    have e : Γ ⊢[PRAAx] two*(two*D 17*D 6) ≐ D 25 := by
      have du : Γ ⊢[PRAAx] two*D 17 ≐ D 18 :=
        (mul_comm _ _).eqTrans (pw_succ two (num 17)).eqSymm
      have dv : Γ ⊢[PRAAx] D 18*D 6 ≐ D 24 :=
        (pw_add two (num 18) (num 6)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
      exact (congrMul (.eqRefl _) ((congrMul du (.eqRefl _)).eqTrans dv)).eqTrans
        ((mul_comm _ _).eqTrans (pw_succ two (num 24)).eqSymm)
    exact le_congr (.eqRefl _) e (mul_le_mul_left two (Common.mul_le_mul (mul_le_mul_left two uBound) vBound))
  have atMost32 : Γ ⊢[PRAAx] le (two*num 9) (num 32) :=
    le_of_eq_add (d := num 14) (by ipra_ring)
  have extra : Γ ⊢[PRAAx] le (two*num 9) (D 25) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 2 5).eqSymm atMost32) (unit_monotone (by ipra_le 20))
  have all : Γ ⊢[PRAAx] le (two*tailConstant one) (D 26) :=
    le_congr (by dsimp only [tailConstant,U,V]; ipra_ring)
      ((pw_succ two (num 25)).eqTrans (by ipra_ring)).eqSymm (add_le_add₂ double extra)
  have bits : Γ ⊢[PRAAx] le (binaryLength (two*tailConstant one)) (num 26) := by
    refine .orE (lt_or_le (num 26) (binaryLength (two*tailConstant one))) ?_ Prf.hyp0
    exact .botE _ ((GaussianRootSchedule.binary_length_minimal _ _ Prf.hyp0).impE all.wk)
  have twice := mul_le_mul_left two bits
  have result := add_le_add_right (num 5*binaryLength q+two) twice
  exact le_congr (by dsimp only [headLogBudget,headStage,start]; ipra_ring) (by ipra_ring) result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowNearOneHeadScale
