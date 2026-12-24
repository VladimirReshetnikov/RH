import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathProgram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaugeMinimum

/-! # A nonzero integral minimizer at every time

The score of the seed itself is a sufficient search radius.
It can change with time because minimality holds on the entire lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open RationalColumnHeight (height height_zero zero_of_height_zero)
open RationalColumnSearch (best subst_best minimizes minimizes_at)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d M t X Y e : PTm n}

def pick (G d M t e : PTm n) := best program d (score G d M t e) (inputs G d M t)

ipra_subst pick [subst_best,subst_score,subst_inputs]

theorem pick_spec (t : PTm n) (ig : Γ ⊢[PRAAx] integerRect G d d)
    (hm : Γ ⊢[PRAAx] le one M) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    let X := pick G d M t e
    Γ ⊢[PRAAx] integerRect X d one ⋏ neg (vecZero X d) ⋏
      minimizes program X d (inputs G d M t) := by
  have cap := le_congr (program_at (Γ := Γ) G d M t e).eqSymm (.eqRefl _) (le_refl _)
  ipra_rcases RationalColumnSearch.minimum (program_regular t ig hm) ie live cap as
    ⟨ix,nz,_,least⟩
  exact .andI ix (.andI nz least)

theorem pick_lower (t : PTm n) (ig : Γ ⊢[PRAAx] integerRect G d d)
    (hm : Γ ⊢[PRAAx] le one M) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    lower Γ (score G d M t) d (score G d M t (pick G d M t e)) := by
  intro Y iy
  have opt := (pick_spec t ig hm ie live).andE₂.andE₂
  ipra_cases eq_or_ne (height Y d) zero as [off,on] with [iy,opt]
  · exact .orI₁ (zero_of_height_zero off)
  · have nz : _ ⊢[PRAAx] neg (vecZero Y d) := .impI (on.wk.impE (height_zero Prf.hyp0))
    exact .orI₂ (le_congr (program_at _ _ _ _ _) (program_at _ _ _ _ _) (minimizes_at opt iy nz))

#print axioms subst_pick
#print axioms pick_spec
#print axioms pick_lower

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
