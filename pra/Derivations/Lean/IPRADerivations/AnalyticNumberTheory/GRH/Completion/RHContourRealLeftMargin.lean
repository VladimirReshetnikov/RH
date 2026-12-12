import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealDeterminantStep

/-! Pay one scheduled character-table margin from the already
established margin prefix and the current root slope. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealLeftMargin

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (ordinals)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open MarginFamilyCharacterMargin (outer_at data_at size_at cap_positive)
open MarginFamilyCharacters (charTableF charRootsF charData charCap character_nonempty character_degree)
open MarginFamilyPropagation (familyMesh rootLogStage transferNum transferDen transfer_num_at transfer_den_at)
open MarginStepInduction (marginAt allBelow)
open QuarticTaylorCoefficientProgram (anchor)
open RationalValueBounds (upper_congr)
open RealSegmentChoice (choice_rate)
open RealSegmentClose (character_close_schema)
open RealSegmentMargin (closeNum close_num_at positivityStage)
open RealSegmentRoots (character_root_sum_model)
open RHContourRealMeshApart (guards det numProgram denProgram)
open VerticalSchemaApart (fine_mesh_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem advance (q J k kp a D Gn B Ek S : PTm 1) (ctr : PTm 2) (h T t U i x : PTm n)
    (fixed : Γ ⊢[PRAAx] guards q J k kp a D Gn B Ek S x T t U)
    (hi : Γ ⊢[PRAAx] lt i T)
    (hS : Γ ⊢[PRAAx] le (num 32) (inst1 S x))
    (hh : Γ ⊢[PRAAx] bounded h one (inst1 S x))
    (hρ : Γ ⊢[PRAAx] bounded (inst2 ctr i x) (anchor (inst1 J x)) one)
    (mesh : Γ ⊢[PRAAx] familyMesh charTableF ctr (ordinals (succ (count (inst1 q x))))
      (charData (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x))
      (succ (count (inst1 q x))) h (num 16) (charCap (inst1 q x) (inst1 J x)) i x)
    (slope : Γ ⊢[PRAAx] positivityStage ctr (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)
      h (inst1 Gn x) (inst1 S x) i x)
    (prior : Γ ⊢[PRAAx] allBelow (det q J k kp ctr) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) i x) :
    Γ ⊢[PRAAx] marginAt (det q J k kp ctr) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) (succ i) x := by
  let Q := inst1 q x
  let J₀ := inst1 J x
  let k₀ := inst1 k x
  let p₀ := inst1 kp x
  let f := ordinals (succ (count q))
  let y := charData q J k kp
  let N := succ (count q)
  let Ee := closeNum (num 16) q J B
  let M := charCap q J
  let x₀ := inst2 ctr i x
  let D₀ := inst1 D x*(two*pw two (two*(U*succ (inst1 Gn x))))
  let Num := transferNum N one S Ee Ek Gn S
  let Den := transferDen S Ek S
  unfold guards at fixed
  ipra_rcases fixed as ⟨hq,hk,hsp,hD,hEk,ha,hU,eS,ht,hT,hEk1,hEk2,hB,small,hEkN⟩
  have hS₁ : Γ ⊢[PRAAx] le one (inst1 S x) := le_trans (by ipra_pos) hS
  have hB₁ : Γ ⊢[PRAAx] le one (inst1 B x) := by
    have base : Γ ⊢[PRAAx] le one (D₀*pw (charCap Q J₀) (count Q)) := by
      ipra_pos with [hD,cap_positive (Γ := Γ) Q J₀] using [D₀]
    exact le_trans base hB
  have D₁ : Γ ⊢[PRAAx] le one D₀ := by ipra_pos with [hD] using [D₀]
  have floor := fine_mesh_floor ctr q J k kp a D Gn B Ek S T x i i t U (le_refl _) (le_of_lt hi)
    hD hEk ha hU eS ht hT hEkN prior
  have close := character_close_schema Q J₀ k₀ p₀ x₀ (num 16) (inst1 a x) D₀ (inst1 B x) (inst1 Ek x)
    hq hk hsp mesh.andE₂.andE₁ hρ (by ipra_pos) D₁ hB₁ hEk hEk1 hEk2 mesh.andE₂.andE₂ floor
    (le_trans hB (by ipra_le! with [mul_le_mul_left (inst1 B x) ha])) small
  have hd : inst1 (num 16 : PTm 1) x = num 16 := by simp [inst1]
  have roots : Γ ⊢[PRAAx] rootLogStage charTableF charRootsF ctr (inst1 f x) (inst1 y x) (inst1 N x)
      h (inst1 Ee x) (inst1 Ek x) (inst1 Gn x) (inst1 S x) i x := by
    unfold rootLogStage
    simp only [f,y,N,outer_at,data_at,size_at]
    exact .andI (by simp only [Ee,close_num_at,hd]; exact close)
      (upper_congr (congrFst (qmul_congr (.eqRefl h)
        (character_root_sum_model Q J₀ k₀ p₀ x₀).eqSymm)) (.eqRefl _) (.eqRefl _) (.eqRefl _) slope)
  have hs : inst1 (one : PTm 1) x = one := by simp [inst1]
  have hden : Γ ⊢[PRAAx] le one (inst1 Den x) := by
    simp only [Den,transfer_den_at]
    ipra_pos with [hS₁,hEk]
  have rate : Γ ⊢[PRAAx] le (inst1 Num x) (inst1 Den x) := by
    simp only [Num,Den,transfer_num_at,transfer_den_at,N,size_at,hs]
    have need := cap_positive (Γ := Γ) Q J₀
    have ht₁ := RealSegmentChoice.choice_factor_positive _ t (by ipra_pos with [hD,hU,need])
      (FinePositionChoice.fine_factor _ _ ht)
    exact le_of_lt (choice_rate (inst1 Gn x) (inst1 S x) (inst1 Ek x) (inst1 Ee x)
      (succ (count Q)) t eS ht₁ hEk hEkN)
  apply RHContourRealDeterminantStep.advance charTableF charRootsF ctr f y N a D Gn S (num 16) one S M Ee Ek h i x
  · simp only [f,y,N,outer_at,data_at,size_at]
    exact character_nonempty Q J₀ k₀ p₀
  · simp only [f,y,N,outer_at,data_at,size_at]
    exact character_degree Q J₀ k₀ p₀
  · rw [hd]; ipra_pos
  · exact hS₁
  · rw [hs]; exact le_refl _
  · simp only [M,MarginFamilyCharacterMargin.cap_program]; exact cap_positive Q J₀
  · rw [hs]; exact hh
  · rw [hs,hd]; exact le_congr (by ipra_ring) (.eqRefl _) hS
  · exact hD
  · exact hEk
  · exact hden
  · exact rate
  · simp only [f,y,N,M,outer_at,data_at,size_at,MarginFamilyCharacterMargin.cap_program,hd]
    exact mesh
  · exact roots
  · exact prior

#print axioms advance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealLeftMargin
