import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathOptimum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathComparison

/-! # Uniform estimates for the chosen minimizers

Use the finite search at both times. No minimum or score ratio
is required as an input. The bound at the last time only needs
one short image of the initial matrix. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalColumnHeight (height)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (adj)
open RationalIntegralBlocks (integerBasis integerRect integer_regular)
open RationalIntegralRepresentation (factor norm)
open RationalMatrixAlgebra (matMul)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d M t X Y e : PTm n} {E D a u γ r : PTm n}

theorem pick_norm (t : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one M) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    Γ ⊢[PRAAx] le (norm E d (pick (regRep E d a) d M t e)) (pw (factor d D) d) := by
  have ig := integer_regular base ia
  ipra_rcases pick_spec t ig hm ie live as ⟨ix,nz,_⟩
  exact path_norm field base cap ia ix hd hm nz (pick_lower t ig hm ie live)

theorem pick_adjacent (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one M) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hu : Γ ⊢[PRAAx] le u t) (ht : Γ ⊢[PRAAx] le t (two*u)) :
    let G := regRep E d a
    let X := regRep E d (pick G d M t e)
    Γ ⊢[PRAAx] le (height (matMul (adj X d) (pick G d M u e) d d one) d)
      (stepBound d (factor d D) two) := by
  have ig := integer_regular base ia
  ipra_rcases pick_spec t ig hm ie live as ⟨ix,nz,_⟩
  have ratio := adjacent_score hu ht ix nz (pick_lower u ig hm ie live)
  exact path_step field base cap ia ix hd hm nz (pick_lower t ig hm ie live)
    (pick_spec u ig hm ie live).andE₁ Common.one_le_two ratio

theorem pick_last (ig : Γ ⊢[PRAAx] integerRect G d d)
    (hm : Γ ⊢[PRAAx] le one M) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hr : Γ ⊢[PRAAx] le one r) (iγ : Γ ⊢[PRAAx] integerRect γ d one)
    (nz : Γ ⊢[PRAAx] neg (vecZero γ d)) (small : Γ ⊢[PRAAx] le (height γ d) M)
    (image : Γ ⊢[PRAAx] le (height (matMul G γ d d one) d) r) :
    Γ ⊢[PRAAx] le (height (matMul G (pick G d M (M*M) e) d d one) d) r :=
  last_height hm hr iγ nz small image (pick_lower _ ig hm ie live)

#print axioms pick_norm
#print axioms pick_adjacent
#print axioms pick_last

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
