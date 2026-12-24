import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathMove
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathBound

/-! # One jump preserves the inverse and controls height

The growth factor includes one for the stationary steps after
the path reaches the seed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
set_option maxHeartbeats 900000
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_regular)
open RationalIntegralRepresentation (factor subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnHeight (height subst_height)
open RationalColumnKey (subst_transition)
open RationalIntegralRepresentation (inversePair subst_inversePair orbit subst_orbit)
open RationalStarAlgebraTraceForm (subst_algMul subst_regRep)
open RationalIntegralRepresentation (inverse_mul orbit_transfer norm_nonzero subst_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a z t I : PTm n}

def growth (d D e : PTm n) := succ (factor d D * numeratorBound d D e)

ipra_subst growth [subst_factor,subst_numeratorBound]

theorem read_pair {V W b : PTm n} (eq : Γ ⊢[PRAAx] z ≐ pairT V W)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (h : Γ ⊢[PRAAx] le (height (orbit E d a (column (regRep E d a) d e i) V) d) b) :
    Γ ⊢[PRAAx] valid E e d z ⋏ le (size E e d a z i) b := by
  have f := (congrFst eq).eqTrans (fst_pair V W)
  have g := (congrSnd eq).eqTrans (snd_pair V W)
  unfold valid size
  ipra_rw [f,g] using [subst_inversePair,subst_height,subst_orbit]
  exact .andI inv h

theorem growth_pos (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hz : Γ ⊢[PRAAx] valid E e d z)
    (hi : Γ ⊢[PRAAx] le one i) :
    let next := move E e d D a z i
    Γ ⊢[PRAAx] valid E e d next ⋏ le (size E e d a next (jump E e d D a i))
      (growth d D e * size E e d a z i) := by
  dsimp only
  have ig := integer_regular base ia
  let j := jump E e d D a i
  have x := column_spec (succ j) ig ie live
  have y := column_spec i ig ie live
  have r := column_spec j ig ie live
  ipra_rcases jump_unit field base cap ia hd ie live hi as ⟨iv,iw,eq,_,inv,_⟩
  have h := orbit_transfer field.andE₁ base cap ia x.andE₁ y.andE₁ r.andE₁ iv hz.andE₁
    (norm_nonzero field x.andE₂) (column_step j field base cap ia hd ie live) eq
  exact read_pair (move_pos E e d D a z hi)
    (inverse_mul field.andE₁ base (.andI iv (.andI iw inv)) hz)
    (le_trans h (mul_le_mul_right _ (le_succ_self _)))

theorem growth_step (i : PTm n) (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hz : Γ ⊢[PRAAx] valid E e d z) :
    let next := move E e d D a z i
    Γ ⊢[PRAAx] valid E e d next ⋏ le (size E e d a next (jump E e d D a i))
      (growth d D e * size E e d a z i) := by
  dsimp only
  ipra_cases lt_or_le zero i as [pos,lo] with [field,base,cap,ia,hd,ie,live,hz]
  · exact growth_pos field base cap ia hd ie live hz pos
  · ipra_rw [le_antisymm lo (zero_le _),move_zero,jump_zero] using
      [subst_move,subst_jump,subst_valid,subst_size]
    exact .andI hz (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right _ (Common.one_le_succ _)))

#print axioms subst_growth
#print axioms read_pair
#print axioms growth_pos
#print axioms growth_step

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
