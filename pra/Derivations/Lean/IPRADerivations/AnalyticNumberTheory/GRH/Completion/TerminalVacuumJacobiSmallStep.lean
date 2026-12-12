import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiJointQuotientSchedule
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusArithmetic
import IPRADerivations.DiophantineNumberTheory.KhinchinReduced

/-! A sufficiently small physical step pays the actual adaptive
Fourier cutoff. The cutoff grows only linearly with the dyadic index
of the inverse step. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSmallStep

open_ipra
open LeanProofs.IPRA.Division (lt_mul_succ_quo le_quo_of_mul_le quo_mul_le)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianBalancedRadiusArithmetic (unit_strict)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_double)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow)
open TerminalVacuumJacobiAcrossQuotient (minimumIndex)
open TerminalVacuumJacobiGaugeDecay (rowCap)
open TerminalVacuumJacobiGaugeNameQuotient (valueAccuracy)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiJointQuotientSchedule (schedule valueBudget derivativeBudget)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumJacobiVerticalIncrement (extent)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def inverseIndex (N m : PTm n) := binaryLength (succ (quo N m))
def reserve (N m : PTm n) := unit (inverseIndex N m)

def valueCharge (d E : PTm n) :=
  (num 8*rowCap)*TerminalVacuumJacobiNormalizedGaugeCofinal.cost d*(num 8*E)

def cutoffConstant (d B E : PTm n) :=
  (num 8+binaryLength (valueCharge d E))+
    TerminalVacuumJacobiDerivativeCofinal.head B (derivativeBudget d B E)+num 8+num 4+B

def threshold (d B E : PTm n) := num 4+num 32*extent d*succ (cutoffConstant d B E)

private theorem inverse_dyadic (N m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (short : Γ ⊢[PRAAx] le m N) :
    Γ ⊢[PRAAx] le N (reserve N m*m) ⋏ le (reserve N m*m) (num 4*N) := by
  let q := quo N m
  let A := reserve N m
  have form := Common.pos_of_one_le' m hm
  have hq : Γ ⊢[PRAAx] le (succ q) A := (binary_length_correct _).andE₁
  have first := lt_mul_succ_quo (x := N) form
  have low : Γ ⊢[PRAAx] le N (A*m) :=
    le_trans (le_of_lt first) (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left m hq))
  have ht : Γ ⊢[PRAAx] le A (two*succ q) := binary_length_double _ (Common.one_le_succ q)
  have mq := quo_mul_le (x := N) form
  have high : Γ ⊢[PRAAx] le (A*m) (num 4*N) := by
    ipra_le 𝔞 m*sl ht+2*sl mq+2*sl short
  exact .andI low high

private theorem exponent_floor (N m T : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (small : Γ ⊢[PRAAx] le (unit T*m) N) :
    Γ ⊢[PRAAx] le T (inverseIndex N m) := by
  let j := inverseIndex N m
  have form := Common.pos_of_one_le' m hm
  have quotient := le_quo_of_mul_le form (le_congr (mul_comm _ _) (.eqRefl _) small)
  have cap := (binary_length_correct (Γ := Γ) (succ (quo N m))).andE₁
  have dyad : Γ ⊢[PRAAx] le (unit T) (unit j) :=
    le_trans (le_trans quotient (le_succ_self _)) cap
  exact .orE (lt_or_le j T) (le_lt_absurd _ dyad.wk (unit_strict j T Prf.hyp0)) Prf.hyp0

private theorem cutoff_upper (N d H B E j : PTm n) :
    Γ ⊢[PRAAx] le (maxFrequency B (succ (schedule N d H B (unit j) E).lastMode))
      (two*(cutoffConstant d B E+num 3*j)) := by
  let C := valueCharge d E
  let V := valueBudget d (unit j) E
  let D := derivativeBudget d B E
  let J := (schedule N d H B (unit j) E).lastMode
  have hC : Γ ⊢[PRAAx] le C (unit (binaryLength C)) := (binary_length_correct C).andE₁
  have hv := mul_le_mul_right (unit j) hC
  have vv : Γ ⊢[PRAAx] le ((num 8*rowCap)*V) (unit (binaryLength C+j)) :=
    le_congr (by unfold V C valueBudget valueAccuracy valueCharge; ipra_ring)
      (pw_add two (binaryLength C) j).eqSymm hv
  have lv := binary_length_le_of_le_pow _ _ vv
  have vv2 : Γ ⊢[PRAAx] le (unit j*unit j) (unit (two*j)) := le_congr
    (GaussianBalancedRadiusArithmetic.unit_square j).eqSymm (.eqRefl _) (le_refl _)
  have la := binary_length_le_of_le_pow _ _ vv2
  change Γ ⊢[PRAAx] le (two*(succ J+num 3+B)) (two*(cutoffConstant d B E+num 3*j))
  change Γ ⊢[PRAAx] le (two*(succ ((num 8+binaryLength ((num 8*rowCap)*V))+
    TerminalVacuumJacobiDerivativeCofinal.head B D+(num 8+binaryLength (unit j*unit j)))+num 3+B))
    (two*((num 8+binaryLength C)+TerminalVacuumJacobiDerivativeCofinal.head B D+num 8+num 4+B+num 3*j))
  ipra_le 2*sl lv+2*sl la

private theorem exponential_budget (N d H B E j : PTm n) (high : Γ ⊢[PRAAx] le (threshold d B E) j) :
    Γ ⊢[PRAAx] le (num 4*(extent d*maxFrequency B (succ (schedule N d H B (unit j) E).lastMode))) (unit j) := by
  let F := cutoffConstant d B E
  let L := extent d
  let M := maxFrequency B (succ (schedule N d H B (unit j) E).lastMode)
  have j4 : Γ ⊢[PRAAx] le (num 4) j := le_trans (le_add_right _ _) high
  have hj := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) j4
  have big : Γ ⊢[PRAAx] le (num 32*L*succ F) j := le_trans (le_add_left _ _) high
  have linear : Γ ⊢[PRAAx] le (num 4*(L*M)) (num 32*L*succ F*j) := by
    have fm : Γ ⊢[PRAAx] le M (two*(F+num 3*j)) := cutoff_upper N d H B E j
    ipra_le 4*𝔞 L*sl fm+8*𝔞 L*𝔞 F*sl hj+24*𝔞 L*𝔞 F*𝔞 j+8*𝔞 L*𝔞 j
  exact le_trans (le_trans linear (mul_le_mul_right j big)) (LeanProofs.IPRA.DiophantineNumberTheory.KhinchinReduced.sq_le_two_pow j4)

/-- One dyadic physical neighborhood, independent of the rational
representation, supplies the short vertical and adaptive cutoff
guards. The inverse step reserve is computed from the actual size. -/
theorem paid (N d H B E : PTm n) (u v : ZT n)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (threshold d B E)*size u v) N) :
    let m := size u v
    let A := reserve N m
    Γ ⊢[PRAAx] le one A ⋏ le N (A*m) ⋏ lt (zabs v) N ⋏
      le (extent d*maxFrequency B (succ (schedule N d H B A E).lastMode)*m) N := by
  intro m A
  let T := threshold d B E
  let j := inverseIndex N m
  let F := extent d*maxFrequency B (succ (schedule N d H B A E).lastMode)
  have t4 : Γ ⊢[PRAAx] le (num 4) T := le_add_right _ _
  have big : Γ ⊢[PRAAx] le (two*m) N :=
    le_trans (mul_le_mul_right m (le_trans (le_congr (.eqRefl two) (pw_numeral 2 1).eqSymm (le_refl two))
      (unit_monotone (le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) t4)))) small
  have short : Γ ⊢[PRAAx] lt m N := le_trans (by ipra_le sl step) big
  have relative := inverse_dyadic N m step (le_of_lt short)
  have cutoff : Γ ⊢[PRAAx] le (num 4*F) A := exponential_budget N d H B E j (exponent_floor N m T step small)
  have cleared : Γ ⊢[PRAAx] le (num 4*(F*m)) (num 4*N) :=
    le_trans (le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right m cutoff)) relative.andE₂
  have f := mul_le_cancel_at
    (Common.pos_of_one_le (by ipra_le! : Γ ⊢[PRAAx] le one (num 4))) cleared
  have vertical : Γ ⊢[PRAAx] le (zabs v) m := le_add_left _ _
  exact .andI (unit_positive j) (.andI relative.andE₁ (.andI (lt_of_le_of_lt vertical short) f))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSmallStep
