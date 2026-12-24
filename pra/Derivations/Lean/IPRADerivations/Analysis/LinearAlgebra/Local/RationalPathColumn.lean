import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPathSeed
import IPRADerivations.Foundations.GuardedTotalization

/-! # The full path with its prescribed initial column

Use the seed at time zero and the chosen minimizer at every
positive time. Only positive times require a norm bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect)
open RationalIntegralRepresentation (factor norm subst_norm)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d e i : PTm n} {E D a : PTm n}

def column (G d e i : PTm n) := sel (eqb i zero) e (pick G d (span G d e) i e)

ipra_subst column [sel,subst_eqb,subst_pick,subst_span]

theorem column_zero (G d e : PTm n) : Γ ⊢[PRAAx] column G d e zero ≐ e :=
  sel_one (eqb_of_eq (.eqRefl _))

theorem column_pos (G d e : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] column G d e i ≐ pick G d (span G d e) i e :=
  sel_zero (eqb_of_ne (OrderTactics.ne_zero_of_one_le hi))

theorem column_spec (i : PTm n) (ig : Γ ⊢[PRAAx] integerRect G d d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d)) :
    let X := column G d e i
    Γ ⊢[PRAAx] integerRect X d one ⋏ neg (vecZero X d) := by
  dsimp only
  ipra_cases eq_or_ne i zero as [off,on] with [ig,ie,live]
  · ipra_rw [off,column_zero] using [subst_column,subst_integerRect,neg,subst_vecZero]
    exact .andI ie live
  · have h : _ ⊢[PRAAx] column G d e i ≐ pick G d (span G d e) i e :=
      sel_zero (eqb_of_ne on)
    ipra_rw [h] using [subst_integerRect,neg,subst_vecZero]
    have p := pick_spec i ig (span_pos G d e) ie live
    exact .andI p.andE₁ p.andE₂.andE₁

theorem column_norm (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect a d one) (hd : Γ ⊢[PRAAx] le one d)
    (ie : Γ ⊢[PRAAx] integerRect e d one) (live : Γ ⊢[PRAAx] neg (vecZero e d))
    (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] le (norm E d (column (regRep E d a) d e i)) (pw (factor d D) d) := by
  ipra_rw [column_pos _ _ _ hi] using [subst_norm]
  exact pick_norm i field base cap ia hd (span_pos _ _ _) ie live

#print axioms subst_column
#print axioms column_zero
#print axioms column_pos
#print axioms column_spec
#print axioms column_norm

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
