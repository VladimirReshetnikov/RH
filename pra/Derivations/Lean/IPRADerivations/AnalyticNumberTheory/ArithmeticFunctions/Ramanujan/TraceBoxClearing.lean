import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitTransport
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelRows

/-! # Clearing extra denominators in a trace slot

For a slot X with denominator P H, the cofactor identity recovers
the principal test on X at H D. This forces H to divide X. After
cancellation the conductor conditions apply to X/H, even if H
shares factors with both P and D. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
  (rank subst_rank split_iff split_multiple different_to_level)
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (principal_quotients principal_multiple)
open LeanProofs.IPRA.ZB (quotientRow)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mixed_forces_level (f g : ZB) (T P K x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] mixedAt f g (pred P) T (P*K) x η.re η.im ⟶
      levelAt f g (rank (pred P)) T K x η.re η.im := by
  ipra_rw [congrMul (Common.pos_of_one_le hp) (.eqRefl K)] using [subst_mixedAt,subst_levelAt,subst_rank]
  have h := Common.one_le_mul _ _ (Common.one_le_succ (pred P)) hk
  exact .impI (different_to_level f g _ T K x η hk.wk
    (((split_iff f g _ T _ x η h).wk.iffMp Prf.hyp0).andE₂))

theorem mixed_cancel (f g : ZB) (T P H D x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] levelAt f g (rank (pred P)) T (H*D) x η.re η.im) :
    Γ ⊢[PRAAx] Fm.iff (mixedAt f g (pred P) T (P*(H*D)) x η.re η.im)
      (mixedAt (quotientRow f) (quotientRow g) (pred P) T (P*D) (pairT H x) η.re η.im) ⋏
      levelAt (quotientRow f) (quotientRow g) (phi P) T D (pairT H x) η.re η.im := by
  have a := principal_quotients f g _ _ η H D (rank (pred P)) x hh hd hn h
  refine .andI ?_ ?_
  · have e : Γ ⊢[PRAAx] P*(H*D) ≐ H*(P*D) := by ipra_ring
    ipra_rw [e] using [Fm.iff,subst_mixedAt]
    exact split_multiple f g _ _ _ T H _ x _ η hh (Common.one_le_mul _ _ hp hd) a.andE₁ a.andE₂
  · ipra_rw [← rank_phi P hp] using [subst_levelAt]
    exact (principal_multiple f g _ _ _ _ η H D _ x _ hh hd a.andE₁ a.andE₂).iffMp h

theorem cleared_slot (f g : ZB) (T P H D l x : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one)
    (ht : Γ ⊢[PRAAx] dvd P (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (mixedAt f g (pred P) T (P*(H*D)) x η.re η.im)
      (localConditions (quotientRow f) (quotientRow g) T P l (pairT H x) ⋏
        levelAt f g (phi P) T (H*D) x η.re η.im) := by
  have a := mixed_forces_level f g T P _ x η hp (Common.one_le_mul _ _ hh hd)
  have b := level_slot (quotientRow f) (quotientRow g) T P D l (pairT H x) η hp hd hn hc ht
  ipra_rw [← rank_phi P hp] using [Fm.iff,subst_mixedAt,subst_localConditions,subst_levelAt]
  refine .iffI ?_ ?_
  · ipra_enter_only [h] with [a,b,hp,hh,hd,hn]
    have t := a.impE h
    have u := mixed_cancel f g T P H D x η hp hh hd hn t
    exact .andI (b.iffMp (u.andE₁.iffMp h)).andE₁ t
  · ipra_enter_only [h] with [b,hp,hh,hd,hn]
    have u := mixed_cancel f g T P H D x η hp hh hd hn h.andE₂
    exact u.andE₁.iffMpr (b.iffMpr (.andI h.andE₁ u.andE₂))

#print axioms mixed_forces_level
#print axioms mixed_cancel
#print axioms cleared_slot

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
