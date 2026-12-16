import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeReading
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRange

/-! Recover primality and the individual b^10 to b^11 windows for the same
class collision used by the norm and the principal product. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkPrincipal

open_ipra
open Primes (prime)
open PrincipalLevelComputedNorm (classCount class_count_eq principalProduct)
open PrincipalLevelComputedRows (computedRows)
open PrincipalLevelPrimeWindowScan (allAvailable parameters seedTerm windowPrime window_rows_of_availability)
open PrincipalLevelSplitRoot (formConstant)
open PrincipalLevelWindowNorm (label labels_range)
open PrimeRemainderPrincipalPrimeWindows (window_bounds windowRows windowRow selected_window_room)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel
  (cofinalBase cofinal_cutoff_bounds cutoffWithPrincipal farCutoff field_count_fits windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus twist_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classes := label (formConstant seedTerm) (computedRows windowPrime seedTerm)

def first (d Q b W : PTm n) :=
  let x := parameters Q b W d
  inst2 windowPrime (Pigeonhole.phpI classes (classCount d Q b W) x) x

def second (d Q b W : PTm n) :=
  let x := parameters Q b W d
  inst2 windowPrime (Pigeonhole.phpJ classes (classCount d Q b W) x) x

open SpreadLinkFilling (interval)

def fields (d Q b W : PTm n) :=
  prime (first d Q b W) ⋏ prime (second d Q b W)

def selected (d Q b W : PTm n) :=
  fields d Q b W ⋏ interval b (first d Q b W) ⋏ interval b (second d Q b W)

theorem product (d Q b W : PTm n) :
    Γ ⊢[PRAAx] principalProduct d Q b W ≐ first d Q b W*second d Q b W :=
  .eqRefl _

theorem member (p : PTm 2) (x Q b W h i : PTm n)
    (hi : Γ ⊢[PRAAx] le i h)
    (room : Γ ⊢[PRAAx] le (pw two ((two*h+two)*W)) b)
    (rows : Γ ⊢[PRAAx] windowRows p x Q b W h) :
    Γ ⊢[PRAAx] prime (inst2 p i x) ⋏ interval b (inst2 p i x) := by
  have row : Γ ⊢[PRAAx] windowRow (inst2 p i x) Q b W i := by
    ipra_elim rows at i with [hi] using [windowRows,windowRow,subst_inst2,
      PrimeRemainderPrincipalPrimeWindows.subst_lower,PrimeRemainderPrincipalPrimeWindows.subst_upper]
  have win := window_bounds b W h i hi room
  refine .andI (prime_of_test row.andE₁) ?_
  exact .andI (le_trans win.andE₁ row.andE₂.andE₂.andE₁)
    (le_trans row.andE₂.andE₂.andE₂ win.andE₂)

theorem intervals (d Q b W : PTm n)
    (cong : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (room : Γ ⊢[PRAAx] le (pw two ((two*classCount d Q b W+two)*W)) b)
    (supply : Γ ⊢[PRAAx] allAvailable Q b W (classCount d Q b W)) :
    Γ ⊢[PRAAx] selected d Q b W := by
  let x := parameters Q b W d
  let D := formConstant seedTerm
  let r := computedRows windowPrime seedTerm
  have hD : Γ ⊢[PRAAx] le one (inst1 D x) := by
    ipra_rcases zero_or_succ (inst1 D x) as e | e with [cong]
    · have read : _ ⊢[PRAAx] (two*two)*inst1 D x ≐ d+one := class_count_eq d Q b W cong
      have bad := read.eqSymm.eqTrans ((congrMul (.eqRefl _) e).eqTrans (mul_zero _))
      exact le_lt_absurd _ (le_congr (.eqRefl _) bad (le_add_left one d)) (le_refl one)
    · exact Common.one_le_of_pos e
  have collision := Pigeonhole.pigeonhole (labels_range D r x hD)
  have rows := window_rows_of_availability Q b W d _ supply
  have right := collision.andE₂.andE₁
  have left := le_trans (le_of_lt collision.andE₁) right
  have a := member _ _ _ _ _ _ _ left room rows
  have b' := member _ _ _ _ _ _ _ right room rows
  exact .andI (.andI a.andE₁ b'.andE₁) (.andI a.andE₂ b'.andE₂)

theorem cofinal {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (sixteen : Γ ⊢[PRAAx] dvd (num 16) s.leftModulus)
    (divides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (supply : let Q := progressionModulus s.leftModulus s.twist x
      let b := cofinalBase s x t
      let W := windowWidth s x t
      Γ ⊢[PRAAx] allAvailable Q b W (classCount s.twist Q b W)) :
    let Q := progressionModulus s.leftModulus s.twist x
    let b := cofinalBase s x t
    let W := windowWidth s x t
    Γ ⊢[PRAAx] selected s.twist Q b W := by
  intro Q b W
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have cong := twist_residue s.leftModulus s.twist srcF.andE₁ sixteen divides
  ipra_rcases cofinal_cutoff_bounds s x t srcF srcG places as ⟨ha,hq,qn,far,_⟩
  have npos := le_trans hq qn
  have count := le_congr (class_count_eq _ Q b W cong).eqSymm (.eqRefl _) (field_count_fits s x t large)
  have room := selected_window_room (atNear s x t).geometry.scale _ _ (farCutoff s x t)
    (le_trans (Common.one_le_succ (num 62500)) ha)
    (le_trans count (le_base_pw (Common.one_le_succ (num 9)))) hq npos qn far
  exact intervals _ _ _ _ cong room supply

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkPrincipal
