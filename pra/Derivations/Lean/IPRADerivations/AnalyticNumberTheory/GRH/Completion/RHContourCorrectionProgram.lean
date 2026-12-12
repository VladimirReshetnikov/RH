import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCorrectionChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelGerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon
import IPRADerivations.Foundations.PowerTactics

/-! A corrected real germ is the sum of the regularized model and
the current chart of the finite prefix. Each summand reserves one
bit for adding the two overlap estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ActualScheduleClock (degreeProgram demand)
open ChartDictionaryGerms (sumTable sum_length sum_canonical sum_evaluation sum_overlap sum_disk_cap)
open ChartRecentringAssembly (degree_order)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderLaplaceCoefficientBuffer (buffer_length)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourCorrectionChart (chart size start disk overlap)
open RHContourInitialSplit (table correction corrected)
open ScheduleGuardsHorizon (degree_floor degree_upper)
open WideCapAssembly (wideGermInputs)
open WideCapCoefficients (disk_cap_mono)
open WideTransformCharts (onDatum on_datum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floor (A : PTm n) := num 5*(num 9+binaryLength (A*two))
def radius (B A : PTm n) := B+(A+A*two)

def program (G : PTm 3) (P D : PTm 1) : PTm 3 :=
  sumTable G (chart (onDatum P) (onDatum D) (var 0) degreeProgram) degreeProgram

def strong (G : PTm 3) (H : PR 3) (t k x B : PTm n) :=
  let p := ap3 H t k x
  let C := inst3 G t p x
  let C' := inst3 G (succ t) k x
  (length C ≐ succ (inst3 degreeProgram t p x)) ⋏ diskCap C (num 32) one B one ⋏
    (length C' ≐ succ (inst3 degreeProgram (succ t) k x)) ⋏ chartOverlap C' C (succ (k+two))

ipra_subst floor
ipra_subst radius
ipra_subst strong [subst_length]

theorem read (G : PTm 3) (P D : PTm 1) (t p x : PTm n) :
    let d := inst3 degreeProgram t p x
    inst3 (program G P D) t p x =
      sumTable (inst3 G t p x) (chart (inst1 P x) (inst1 D x) t d) d := by
  simp only [program,inst3,ChartDictionaryGerms.subst_sumTable,RHContourCorrectionChart.subst_chart]
  simp only [← inst3.eq_1,on_datum]
  rfl

theorem initial (g : PrimeRemainderDyadicLaplaceQuadrature.Grid)
    (α τ : PTm 2) (G I d x : PTm n) (hG : Γ ⊢[PRAAx] length G ≐ succ d) :
    let P := table g (correction α τ) d I x
    Γ ⊢[PRAAx] corrected g α τ I d x (sumTable G (chart P d zero d) d) G := by
  intro P
  unfold corrected
  ipra_enter [] with [hG] using [P,subst_length]
  exact (sum_evaluation _ _ _ _ hG (size _ _ _ _)).eqTrans
    (qadd_congr (.eqRefl _) (start _ _ _ (buffer_length _ _ _ _ _)))

theorem paid (A t k x : PTm n) (h : Γ ⊢[PRAAx] le (floor A) k) :
    Γ ⊢[PRAAx] le (A*two*unit (succ (succ (succ (k+two)))))
      (pw (num 128) (succ (inst3 degreeProgram (succ t) k x))) := by
  let j := succ (inst3 degreeProgram (succ t) k x)
  let b := binaryLength (A*two)
  have hk : Γ ⊢[PRAAx] le (num 5) k := by ipra_le! with [h] using [floor]
  have room : Γ ⊢[PRAAx] le (num 9+b) j := degree_floor _ _ _ _ hk h
  have upper : Γ ⊢[PRAAx] le k (num 5*j+num 4) := degree_upper _ _ _ hk
  have digits := mul_le_mul_right (unit (succ (succ (succ (k+two)))))
    (binary_length_correct (Γ := Γ) (A*two)).andE₁
  have fit : Γ ⊢[PRAAx] le (b+succ (succ (succ (k+two)))) (num 7*j) := by
    ipra_le sl upper + sl room + sl (zero_le j)
  exact le_trans digits (le_congr (pw_add two _ _)
    (by ipra_pow_eq using [j]) (pw_le_pw_exp Common.one_le_two fit))

theorem step (G : PTm 3) (P D : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (T t k x A B : PTm n)
    (ht : Γ ⊢[PRAAx] lt t T)
    (hP : Γ ⊢[PRAAx] length (inst1 P x) ≐ succ (inst1 D x))
    (outer : Γ ⊢[PRAAx] diskCap (inst1 P x) (T+num 128) one A one)
    (hk : Γ ⊢[PRAAx] le (floor A) k)
    (hd : Γ ⊢[PRAAx] le (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst1 D x))
    (sizeCap : Γ ⊢[PRAAx] radius B A ≐ inst2 cap t x)
    (model : Γ ⊢[PRAAx] strong G (demand cap extra) t k x B) :
    Γ ⊢[PRAAx] wideGermInputs (program G P D) cap (demand cap extra) t k x := by
  unfold wideGermInputs
  simp only [read]
  simp only [strong] at model
  ipra_rcases model as ⟨len,localCap,len',shift⟩
  have short := degree_order (Γ := Γ) cap extra t k x
  have corr := disk _ _ _ _ _ _ hP (le_of_lt ht) hd outer
  have move := overlap _ _ _ _ _ _ _ _ hP ht hd short outer (paid A t k x hk)
  refine .andI (sum_length _ _ _) (.andI (sum_canonical _ _ _ _) (.andI ?_
    (.andI (sum_length _ _ _) (sum_overlap _ _ _ _ _ _ _ len' (size _ _ _ _)
      len (size _ _ _ _) shift move))))
  ipra_rw [← sizeCap]
  exact sum_disk_cap _ _ _ _ _ _ _ _ len (size _ _ _ _) (le_refl _) localCap corr

theorem terminal (G P D T d A B : PTm n)
    (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (hg : Γ ⊢[PRAAx] diskCap G (num 4) one B one)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (outer : Γ ⊢[PRAAx] diskCap P (T+num 128) one A one) :
    let Q := sumTable G (chart P D T d) d
    Γ ⊢[PRAAx] length Q ≐ succ d ⋏ canonicalCoefficients Q d (succ d) ⋏
      diskCap Q (num 4) one (radius B A) one := by
  intro Q
  exact .andI (sum_length _ _ _) (.andI (sum_canonical _ _ _ _)
    (sum_disk_cap _ _ _ _ _ _ _ _ hG (size _ _ _ _) (le_refl _) hg
      (disk_cap_mono _ _ _ _ (by ipra_le!) (disk P D T T d A hP (le_refl _) hd outer))))

#print axioms initial
#print axioms step
#print axioms terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionProgram
