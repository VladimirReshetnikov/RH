import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicCorrelation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignPermutation

/-! # A finite sum of weighted phase correlations

Each summand reads its own metric and its two column lists. A change
of samples can depend on the index of the summand. The common phase may have any exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalBlockTriangular (matNeg subst_matNeg)
open RationalKroneckerProduct (matMul_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMatrixFamilies (reverses)
open RationalPermutationSum (permutes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G X Y T i p q : PTm 2} {b h m x N z : PTm n}

def data (b h m x : PTm n) := pairT b (pairT h (pairT m x))

ipra_subst data

def products (G X Y : PTm 2) : PTm 2 :=
  let y := sndT (var 1)
  let w := sndT y
  let read := fun P : PTm 2 => inst2 P (var 0) (sndT w)
  correlation (read G) (read X) (read Y) (fstT (var 1)) (fstT y) (fstT w)

theorem products_at (G X Y : PTm 2) (j b h m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (products G X Y) j (data b h m x) ≐
      correlation (inst2 G j x) (inst2 X j x) (inst2 Y j x) b h m := by
  change Γ ⊢[PRAAx] Syn.subst ![j,data b h m x] (products G X Y) ≐ _
  simp only [products,subst_correlation,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [data,subst_inst2,subst_correlation]

def phaseMove (G X Y T i p : PTm 2) (b h m x z j : PTm n) :=
  let k := inst2 p j z
  let S := inst2 T j z
  let r := inst2 i j z
  le one h ⋏ matEq (metricGram (inst2 G k x) S b b) (inst2 G j x) b b ⋏
    matEq (inst2 X k x) (translate S (inst2 X j x) b b h (r+h) m) (b*h) m ⋏
    matEq (inst2 Y k x) (translate S (inst2 Y j x) b b h r m) (b*h) m

ipra_subst phaseMove [subst_matEq,subst_metricGram,subst_translate]

theorem negative_product {j : PTm n} (step : Γ ⊢[PRAAx] phaseMove G X Y T i p b h m x z j) :
    let F := products G X Y
    let d := data b h m x
    Γ ⊢[PRAAx] matEq (inst2 F (inst2 p j z) d) (matNeg (inst2 F j d) m m) m m := by
  dsimp only
  ipra_rw [products_at G X Y (inst2 p j z) b h m x, products_at G X Y j b h m x]
    using [subst_matEq,subst_matNeg]
  dsimp only [phaseMove] at step
  ipra_rcases step as ⟨hh,iso,left,right⟩
  exact matEq_trans (matMul_congr_matEq (matMul_congr_left _ _ _ _
    (transpose_congr_matEq left)) right) (opposite_phase (i := inst2 i j z) _ _ _ hh iso)

def sampleMoves (G X Y T i p q : PTm 2) (N b h m x z : PTm n) :=
  permutes p q N z ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    phaseMove G X Y T i p (Syn.shift b) (Syn.shift h) (Syn.shift m)
      (Syn.shift x) (Syn.shift z) (var 0))

ipra_subst sampleMoves [Syn.shift_subst,Syn.subst_shift,subst_permutes,subst_phaseMove]

theorem reverses_products (moves : Γ ⊢[PRAAx] sampleMoves G X Y T i p q N b h m x z) :
    Γ ⊢[PRAAx] reverses (products G X Y) p q N (data b h m x) m z := by
  have steps := moves.andE₂.allOpen
  refine .andI moves.andE₁ ?_
  ipra_enter [hj] using [subst_matEq,subst_inst2,subst_data,subst_matNeg]
  exact negative_product (steps.wk.impE hj)

#print axioms products_at
#print axioms negative_product
#print axioms reverses_products

end LeanProofs.IPRA.Analysis.RationalNegacyclic
