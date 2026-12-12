import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListLengths
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalSplitCenter

/-! A static mesh budget for the real determinant margins. The path
uses at most three mesh lengths, and all loss factors are fixed before
the length of either split list is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMeshPayment

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (cap_positive)
open RealSegmentMargin (closeNum)
open RHContourRealCentre (denominator)
open RHContourRealMeshApart (guards)
open RHContourRealPath (scale start steps)

variable {Γ : List (Fm PTm 1)} (q J D Gn : PTm 1)

def B := D*(two*pw two (two*(num 3*succ Gn)))*pw (charCap q J) (count q)
def Ek := two*B q J D Gn + succ (count q)*closeNum (num 16) q J (B q J D Gn)
def floor := num 2048*(num 3*(pw (charCap q J) (succ (count q))*D*pw two (two*(num 3*succ Gn))))
def stage := num 550+binaryLength (Ek q J D Gn)

theorem positive (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (floor q J D Gn) ⋏ le one (Ek q J D Gn) := by
  have hM := cap_positive (Γ := Γ) q J
  have b : Γ ⊢[PRAAx] le one (two*B q J D Gn) := by ipra_pos with [hM,hD] using [B]
  exact .andI (by ipra_pos with [hM,hD] using [floor])
    (le_trans b (le_add_right _ _))

theorem short (W C E H : PTm 1) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] le (steps W C E H) (num 3*denominator W E H) := by
  refine le_trans (mul_le_mul_right H (Common.monus_le_self _ _)) ?_
  ipra_le! with [mul_le_mul_right (two*E*H) hW] using [denominator,scale,start]

theorem paid (q J D Gn W C E h k : PTm 1) {Δ : List (Fm PTm 1)}
    (hq : Δ ⊢[PRAAx] le one q) (hD : Δ ⊢[PRAAx] le one D)
    (hW : Δ ⊢[PRAAx] le one W) (hE : Δ ⊢[PRAAx] le one E)
    (fine : Δ ⊢[PRAAx] le (floor q J D Gn) h)
    (late : Δ ⊢[PRAAx] le (stage q J D Gn) k) :
    let H := h*succ Gn
    let S := denominator W E H
    let T := steps W C E H
    let kp := reportSplitStage q J (unit k)
    Δ ⊢[PRAAx] le one H ⋏ le (num 32) S ⋏ guards q J k kp one D Gn (B q J D Gn) (Ek q J D Gn)
      S (var 0) T (W*E*h) (num 3) := by
  intro H S T kp
  have hk : Δ ⊢[PRAAx] le (num 550) k := le_trans (le_add_right _ _) late
  have hk' : Δ ⊢[PRAAx] le one k := le_trans (Common.one_le_succ _) hk
  have hL : Δ ⊢[PRAAx] le (num 8) (unit k) :=
    le_trans (le_trans (by ipra_le!) hk) (le_trans (le_succ_self k) (RationalClosure.succ_le_two_pow k))
  have clk := (RHContourListLengths.clock q J k hq hk').andE₁
  have high : Δ ⊢[PRAAx] le k (succ kp) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (le_trans hk' clk)) clk
  have bits : Δ ⊢[PRAAx] le (Ek q J D Gn) (unit k) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_left _ _) late))
  have pay := positive q J D Gn hD
  have read (a : PTm 1) : inst1 a (var 0 : PTm 1) = a :=
    (congrArg (Syn.subst · a) (funext fun i => by fin_cases i; rfl) :
      inst1 a (var 0 : PTm 1) = Syn.subst var a).trans (Syn.subst_id a)
  have piece : Δ ⊢[PRAAx] le one (pw (charCap q J) (succ (count q))*D*pw two
      (two*(num 3*succ Gn))) := by ipra_pos with [cap_positive (Γ := Δ) q J, hD]
  have huge : Δ ⊢[PRAAx] le (num 2048) (floor q J D Gn) := by
    ipra_le! with [piece] using [floor]
  have hc : Δ ⊢[PRAAx] le (num 32) h := le_trans (by ipra_le!) (le_trans huge fine)
  have he : Δ ⊢[PRAAx] le one (two*(W*E)*succ Gn) := by ipra_pos with [hW,hE]
  simp only [guards,read]
  ipra_split!
  · exact Common.one_le_mul _ _ (le_trans pay.andE₁ fine) (Common.one_le_succ _)
  · ipra_le! with [hc,mul_le_mul_right h he] using [S,H,denominator,scale]
  · exact Common.pos_of_one_le hq
  · exact hk
  · exact report_split_success q J _ hq hL
  · exact hD
  · exact pay.andE₂
  · exact le_refl _
  · ipra_pos
  · unfold S H denominator scale
    ipra_ring
  · exact le_trans fine (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right h (Common.one_le_mul W E hW hE)))
  · exact short W C E H hW
  · exact le_trans bits (unit_monotone (le_succ_self _))
  · exact le_trans bits (unit_monotone high)
  · exact le_refl _
  · exact le_add_right _ _
  · exact le_add_left _ _

#print axioms positive
#print axioms short
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealMeshPayment
