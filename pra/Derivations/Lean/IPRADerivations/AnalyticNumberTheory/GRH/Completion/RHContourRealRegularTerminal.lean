import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealRegularSum

/-! The closed determinant margin pays for a uniform root sum at
the last centre. The bound depends on the starting margin, the
number of decay blocks and the static character cap. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealRegularTerminal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open FarRightSums (untwistedRoots)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum)
open MarginFamilyCharacterMargin (cap_positive)
open MarginStepInduction (allBelow)
open QuarticTaylorCoefficientProgram (anchor)
open RealSegmentMargin (close_num_at)
open RHContourRealMeshApart (guards det numProgram denProgram)
open RHContourRealRegularSum (limit from_margin)
open VerticalSchemaApart (fine_mesh_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (q J D Gn U : PTm n) := limit q J (D*(two*pw two (two*(U*succ Gn))))

ipra_subst amount

theorem terminal (q J k kp a D Gn B Ek S : PTm 1) (c : PTm 2) (x T t U : PTm n)
    (ready : Γ ⊢[PRAAx] guards q J k kp a D Gn B Ek S x T t U)
    (pos : Γ ⊢[PRAAx] canonical (inst2 c T x) ⋏
      bounded (inst2 c T x) (monus (num 8*anchor (inst1 J x)) (num 4)) (num 8))
    (below : Γ ⊢[PRAAx] allBelow (det q J k kp c) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) T x) :
    let R := append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
      (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x))
    Γ ⊢[PRAAx] bounded (rootSum R (length R) (inst2 c T x))
      (amount (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U) one := by
  intro R
  simp only [guards] at ready
  ipra_rcases ready as ⟨hq,hk,hsp,hD,hEk,ha,hU,eS,ht,hT,hEk1,hEk2,floor,small,budget⟩
  have low := fine_mesh_floor c q J k kp a D Gn B Ek S T x T T t U (le_refl _) (le_refl _)
    hD hEk ha hU eS ht hT budget below
  have hB : Γ ⊢[PRAAx] le one (inst1 B x) :=
    le_trans (by ipra_pos with [hD,cap_positive (Γ := Γ) (inst1 q x) (inst1 J x)]) floor
  rw [close_num_at] at budget
  have e16 : inst1 (num 16 : PTm 1) x = num 16 := by simp [inst1]
  rw [e16] at budget
  exact from_margin _ _ _ _ _ _ _ _ _ hq hk hsp pos.andE₁ pos.andE₂ ha
    (by ipra_pos with [hD]) hB hEk hEk1 hEk2 floor small budget low

#print axioms terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealRegularTerminal
