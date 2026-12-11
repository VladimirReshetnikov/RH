import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightLists
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedReportRadiusBudget

/-! At split stage k take the original principal report length
2^k. Its sampling stage is then at least k, and the full list
lengths are bounded by a stage-independent constant times k. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListLengths

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append append_length fold fold_zero
  fold_succ empty_length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open FarRightSums (untwistedRoots twistedRoots rootsF levelData roots_program)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open GaussianTaylorSplitCore (root_count_bound)
open GeneratedExponentTables (count)
open PrincipalTaylorPrescribedBudget (prescribedStage majorantBits prescribed_stage_eq majorant_caps)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorBudgets (termCountFor termCountFor_positive)
open RetainedPrincipalLeftBinMark (principalRoots)
open RetainedReportRadiusBudget (binary_length_le_of_unit binary_length_ge_of_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (q J : PTm n) := num 101 * majorantBits q J + num 4
def slope (q d J : PTm n) :=
  count q * termCountFor q J two + termCountFor q J (factor q J) +
    succ (count q) * termCountFor (q*d) J two

ipra_subst factor [majorantBits]
ipra_subst slope [GeneratedExponentTables.subst_count]

theorem clock (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) :
    let s := prescribedStage q J (unit k)
    Γ ⊢[PRAAx] le k s ⋏ le s (factor q J*k) := by
  intro s
  let a := majorantBits q J
  have h := (majorant_caps q J hq).andE₁
  have e := prescribed_stage_eq (Γ := Γ) q J (unit k)
  have bits : Γ ⊢[PRAAx] binaryLength (num 128*unit k) ≐ num 7+k := by
    have power : Γ ⊢[PRAAx] unit (num 7+k) ≐ num 128*unit k :=
      (pw_add two (num 7) k).eqTrans (congrMul (pw_numeral 2 7) (.eqRefl _))
    exact le_antisymm (binary_length_le_of_unit _ _ (le_congr power (.eqRefl _) (le_refl _)))
      (binary_length_ge_of_unit _ _ (le_congr (.eqRefl _) power (le_refl _)))
  have eq : Γ ⊢[PRAAx] s ≐ a*(num 13+num 11*(num 7+k))+num 4 :=
    e.eqTrans (congrAdd (congrMul (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) bits))) (.eqRefl _))
  exact .andI (le_congr (.eqRefl _) eq.eqSymm (by ipra_le! with [mul_le_mul_right k h] using [a]))
    (le_congr eq.eqSymm (.eqRefl _) (by ipra_le! with [hk,mul_le_mul_left a hk] using [a,factor]))

theorem radius (q J k p a : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hp : Γ ⊢[PRAAx] le p (a*k)) :
    Γ ⊢[PRAAx] le (horizon q J p) (termCountFor q J a*k) := by
  have eq := Common.pos_of_one_le (termCountFor_positive (Γ := Γ) q J p)
  have small : Γ ⊢[PRAAx] le (horizon q J p) (termCountFor q J p) :=
    le_congr (.eqRefl _) eq.eqSymm (le_succ_self _)
  refine le_trans small ?_
  unfold termCountFor
  exact le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
    (mul_le_mul_left _ (by ipra_le! with [hp,hk]))

theorem packet (outer q J k N : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (length (fold rootsF outer (levelData q J k) N)) (N*(termCountFor q J two*k)) := by
  ipra_induct_upto N
  · ipra_rw [fold_zero rootsF outer (levelData q J k),empty_length,zero_mul]
    exact le_refl _
  · ipra_step [ih,_hi]
    ipra_scope i lift Δ
    let o := entry (lift outer) i
    have e := roots_program (Γ := Δ) o (lift q) (lift J) (lift k)
    ipra_rw [fold_succ rootsF (lift outer) (levelData (lift q) (lift J) (lift k)) i,
      append_length,succ_mul]
    refine add_le_add₂ ih (le_congr (congrFst e).eqSymm (.eqRefl _) ?_)
    refine le_trans (root_count_bound _ _ _) (radius (lift q) (lift J) (lift k) (succ (lift k)) two ?_ ?_)
    · exact Order.shift_one_le hk |>.wk.wk
    · have pos : Δ ⊢[PRAAx] le one (lift k) := Order.shift_one_le hk |>.wk.wk
      ipra_le sl pos

theorem all_roots (q d J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) :
    let Ru := append (untwistedRoots q J k) (principalRoots q J (unit k))
    let Rt := twistedRoots q d J k
    Γ ⊢[PRAAx] le (length Ru+length Rt) (slope q d J*k) := by
  intro Ru Rt
  let L := unit k
  let t := reportSplitStage q J L
  have c := clock q J k hq hk
  have h : Γ ⊢[PRAAx] le (succ t) (factor q J*k) :=
    le_congr (Common.pos_of_one_le (le_trans hk c.andE₁)) (.eqRefl _) c.andE₂
  have p : Γ ⊢[PRAAx] le (length (principalRoots q J L)) (termCountFor q J (factor q J)*k) :=
    le_trans (root_count_bound _ _ _) (radius q J k _ _ hk h)
  refine le_congr (congrAdd (append_length _ _).eqSymm (.eqRefl _)) ?_ (add_le_add₂
    (add_le_add₂ (packet _ q J k (count q) hk) p) (packet _ (q*d) J k (succ (count q)) hk))
  unfold slope
  ipra_ring

#print axioms clock
#print axioms packet
#print axioms all_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourListLengths
