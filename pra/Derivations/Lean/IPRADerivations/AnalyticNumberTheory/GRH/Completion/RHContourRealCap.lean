import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPricing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealInitialClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelClock

/-! The full pole-sum cap fits under the prior bound, even with the
uncompressed lists of split roots. Both truncation clocks then use the
same final precision floor. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength)
open PoleSumChart (polarCap polarRadius)
open RHContourInitialStages (stage ceiling positive)
open RHContourListLengths (slope all_roots)
open RHContourMellinModel (regular)
open RHContourRealModelClock (floorAt)
open RHContourRealModelError (errorNumerator)
open RHContourRealPricing (bound charge bits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (R S F M : PTm n) :=
  let E := num 3*F
  (M*E+M*E)+two*(E*polarCap R S F M)

def initialClock (R S F M B : PTm n) :=
  let E := num 3*F
  let A := polarCap R S F M
  RHContourRealInitialClock.floor R S F M E A B

def modelClock (R S F M : PTm n) :=
  floorAt (polarRadius R S F M) (num 3*F) (polarCap R S F M) (num 3)

/-- The actual real stage is linear in the initial demand. The split
lengths are linear in that stage, including the principal report. -/
theorem linear (q d J t F M m p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le m (num 12*p)) :
    let k := stage q d J t m
    let R := regular q J k (unit k)
    let S := twistedRoots q d J k
    Γ ⊢[PRAAx] le (size R S F M) (charge q d J t F M*p) := by
  intro k R S
  have stage_eq := RHContourQueryStages.linear (Γ := Γ) q d J zero m
  ipra_rw [zero_add] at stage_eq
  have hk : Γ ⊢[PRAAx] le k (ceiling q d J t*p) := by
    have fixed := mul_le_mul_left (t+RHContourQueryStages.budget q d J zero) hp
    ipra_le! with [stage_eq,hm,fixed] using [stage,k,ceiling]
  have total : Γ ⊢[PRAAx] le (length R+length S) (slope q d J*(ceiling q d J t*p)) :=
    le_trans (all_roots q d J k hq (positive _ _ _ _ _)) (mul_le_mul_left _ hk)
  let E := num 3*F
  have numbers := add_le_add₂ total (mul_le_mul_left two hp)
  have count : Γ ⊢[PRAAx] le (length R+length S+two) ((slope q d J*ceiling q d J t+two)*p) := by
    ipra_le! with [numbers]
  have root := mul_le_mul_right (M*E) count
  have head := mul_le_mul_left (M*E+M*E) hp
  ipra_le! with [mul_le_mul_left (two*E) root,head] using [charge,size,polarCap,E]

private theorem costs (R S F M B : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hM : Γ ⊢[PRAAx] le one M)
    (hB : Γ ⊢[PRAAx] le one B) (high : Γ ⊢[PRAAx] le (size R S F M) B) :
    let E := num 3*F
    let A := polarCap R S F M
    let Z := polarRadius R S F M
    Γ ⊢[PRAAx] le (Z+(E*A+two*(E+A))) (num 32*B) ⋏
      le (RHContourRealInitialClock.cost R S F M E A B) (num 32*B) := by
  intro E A Z
  have small : Γ ⊢[PRAAx] le Z A := by ipra_le! using [Z,A,polarCap,polarRadius]
  have base : Γ ⊢[PRAAx] le E (M*E) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right E hM)
  have main : Γ ⊢[PRAAx] le A (E*A) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right A (by ipra_le! with [hF] using [E]))
  have room : Γ ⊢[PRAAx] le (M*E+M*E+two*(E*A)) B := high
  have err : Γ ⊢[PRAAx] le (errorNumerator R S F M zero E A) B := by
    unfold errorNumerator
    ipra_rw [zero_add,monus_self,zero_mul]
    ipra_le! with [room,mul_le_mul_left (two*F) small] using [E,Z]
  have prod : Γ ⊢[PRAAx] le (E*A) B :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (E*A) Common.one_le_two))
      (le_trans (le_add_left _ _) room)
  have e : Γ ⊢[PRAAx] le E B := le_trans base (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) room))
  have a := le_trans main prod
  exact .andI (by ipra_le! with [le_trans small a,e,prod,a])
    (by ipra_le! with [hB,err,prod] using [RHContourRealInitialClock.cost])

theorem paid (R S F M L : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hM : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (num 32) L)
    (high : Γ ⊢[PRAAx] le (size R S F M) (bound L)) :
    Γ ⊢[PRAAx] le (modelClock R S F M) (num 512*L) ⋏
      le (initialClock R S F M (bound L)) (num 512*L) := by
  have c := costs R S F M (bound L) hF hM (unit_positive _) high
  exact .andI (by ipra_le! with [bits _ L c.andE₁,hl] using
    [modelClock,floorAt,RHContourRealModelClock.bits])
    (by ipra_le! with [bits _ L c.andE₂,hl] using [initialClock,RHContourRealInitialClock.floor])

theorem correction (A L : PTm n) (ha : Γ ⊢[PRAAx] le A (bound L))
    (hl : Γ ⊢[PRAAx] le (num 32) L) :
    Γ ⊢[PRAAx] le (RHContourCorrectionProgram.floor A) (num 512*L) := by
  have upper := bits (A*two) L (by ipra_le! with [ha])
  ipra_le! with [upper,hl] using [RHContourCorrectionProgram.floor]

#print axioms linear
#print axioms paid
#print axioms correction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCap
