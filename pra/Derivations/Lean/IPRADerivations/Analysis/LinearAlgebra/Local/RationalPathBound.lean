import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathRatio

/-! # Uniform bounds along the path including the initial step

Both the norm at a positive time and the numerator of the move
to the preceding column have bounds independent of a. The last
column gives an image with height to the d-th power at most N(a). -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_regular)
open RationalIntegralRepresentation (factor norm subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnHeight (height height_pos subst_height)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (adj subst_adj weight)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalStarAlgebraTraceForm (subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a X : PTm n}

def numeratorBound (d D e : PTm n) := stepBound d (factor d D) (two * height e d)

ipra_subst numeratorBound [subst_stepBound,RationalIntegralRepresentation.subst_factor,subst_height]

theorem column_step (i : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    let G := regRep E d a
    let X := regRep E d (column G d e (succ i))
    Γ ⊢[PRAAx] le (height (matMul (adj X d) (column G d e i) d d one) d) (numeratorBound d D e) := by
  dsimp only
  have ig := integer_regular base ia
  have hm := span_pos (Γ := Γ) (regRep E d a) d e
  ipra_rcases pick_spec (succ i) ig hm ie live as ⟨ix,nx,_⟩
  have h := column_ratio i ig ie live ix nx
  ipra_rw [column_pos (regRep E d a) d e (Common.one_le_succ i)] using
    [subst_height,subst_matMul,subst_adj,subst_regRep]
  exact path_step field base cap ia ix hd hm nx (pick_lower (succ i) ig hm ie live)
    (column_spec i ig ie live).andE₁ (Common.one_le_two_mul _ (height_pos live)) h

theorem column_last (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (nz : Γ ⊢[PRAAx] le one (weight G d)) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    Γ ⊢[PRAAx] le (pw (height (matMul G (column G d e (finish G d e)) d d one) d) d)
      (weight G d) := by
  ipra_rw [column_pos G d e (finish_pos G d e)] using [subst_height,subst_matMul]
  exact last_power ig nz hd ie live

#print axioms subst_numeratorBound
#print axioms column_step
#print axioms column_last

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
